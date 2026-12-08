// multiplicative_group.go — over a quasi-algebraically closed field the
// multiplicative group has no Galois cohomology in positive degrees. At a
// finite Galois level: Hilbert 90 in degree one, the norm in degree two for
// cyclic groups, induction for p-groups, Sylow subgroups, and Tate's
// criterion. Absolutely: at each level the quotient of the absolute Galois
// group is the Galois group of the level acting on its units.

package galois_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/quasi_closed_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/sylow"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/finite_group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/inflation_restriction"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// MultiplicativeGaloisCohomologyVanishes — Over a quasi-algebraically closed field the multiplicative group has no Galois cohomology in positive degrees, at every finite level and for the separable closure.
var MultiplicativeGaloisCohomologyVanishes = multiplicativeGaloisCohomologyVanishesThm{family.Add(registry.ProofEntry{
	Name: "MultiplicativeGaloisCohomologyVanishes",
	Key:  "prop_ff3348c1c8977198",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A). ∀n:num.",
		Hypotheses: []string{
			"subfield(M, K)",
			"quasi_closed_field(restrict_field(M, K))",
			"0 < n",
		},
		Conclusion: "(∀L:set(A). " +
			"    subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ⇒ " +
			"    cocycles(«levelCochains»(L), n) = coboundaries(«levelCochains»(L), n)) ∧ " +
			"(algebraically_closed_field(M) ⇒ " +
			"    cocycles(«absoluteCochains», n) = coboundaries(«absoluteCochains», n))",
		Abbrev: Abbrev{
			{Name: "units", Text: "λX:set(A). group_integer_module(field_units(restrict_field(M, X)))"},
			{Name: "levelCochains", Text: "λL:set(A). " +
				"    group_cochain_complex(int_ring, galois_group(M, K, L), «units»(L), permutation_map)"},
			{Name: "absoluteCochains", Text: "galois_cochain_complex(int_ring, " +
				"    M, " +
				"    K, " +
				"    «units»(separable_closure(M, K)), " +
				"    permutation_map)"},
			{Name: "H", Text: "λL:set(A). field_automorphisms(M, L, separable_closure(M, K))"},
			{Name: "fixedUnits", Text: "λL:set(A). " +
				"    restrict_module(«units»(separable_closure(M, K)), " +
				"        group_invariants(restrict_group(«G», «H»(L)), " +
				"            «units»(separable_closure(M, K)).carrier, " +
				"            permutation_map))"},
			{Name: "quotientCochains", Text: "λL:set(A). " +
				"    group_cochain_complex(int_ring, " +
				"        quotient_group(«G», «H»(L)), " +
				"        «fixedUnits»(L), " +
				"        coset_action(permutation_map))"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K *Expr[Set[A]], n *Expr[Nat], given Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		hypotheses := a.Conjuncts(
			given,
			"K is a subfield",
			"K is quasi-algebraically closed",
			"the degree is positive")
		subK, quasi, positive := hypotheses[0], hypotheses[1], hypotheses[2]
		a.Show(
			"the unit cohomology vanishes in every positive degree",
			SplitConjAll(
				Case(
					"vanishing at a finite Galois level",
					Derive(func(b *Argument) {
						L := b.FixAs[Set[A]]("L")
						level := b.Assume()
						b.Show(
							"Tate's criterion at the finite level",
							By(M, given, level, At(finiteMultiplicativeGaloisVanishes, ambient, K, L, n)))
					})),
				Case(
					"vanishing for the separable closure",
					Derive(func(b *Argument) {
						closed := b.Assume()
						m, successor := b.ObtainAs[Nat](
							"write the degree as a successor",
							"∃m:num. n = m + 1",
							ByArith(positive, nat_arith.NonzeroIsSucc.At(n)),
							Named("m"))
						closure := b.Have(
							"the separable closure is a subfield",
							"subfield(M, separable_closure(M, K))",
							By(M, closed, subK, At(separable_closure.SeparableClosureSubfield, ambient, K)))
						action := b.Have(
							"the Galois group of the separable closure acts on its units",
							"group_module(int_ring, «G», «units»(separable_closure(M, K)), permutation_map)",
							By(M, closure, At(UnitsGaloisModule, ambient, K, S)))
						levels := b.Have(
							"above every finite Galois level the fixed units have no cohomology in degree n",
							Statement{
								Binders: "∀L:set(A).",
								Hypotheses: []string{
									"subfield(M, L)",
									"K ⊆ L",
									"galois_over(M, K, L)",
								},
								Conclusion: "cocycles(«quotientCochains»(L), n) = coboundaries(«quotientCochains»(L), n)",
							},
							Derive(func(c *Argument) {
								L := c.FixAs[Set[A]]("L")
								level := c.Assume()
								c.Show(
									"the quotient at L is Gal(L/K) acting on the units of L",
									By(successor, M, closed, subK, quasi, level, At(unitsLevelVanishing, ambient, K, L, m)))
							}))
						b.Show(
							"the Galois cohomology of the units vanishes",
							By(
								M,
								closed,
								subK,
								action,
								positive,
								levels,
								At(GaloisCohomologyVanishesFromLevels, ambient, K, b.TermAs[RingOps[Int]]("int_ring"),
									b.TermAs[ModuleOps[Int, A]]("«units»(separable_closure(M, K))"),
									b.TermAs[Fun2[Permutation[A], A, A]]("permutation_map"), n)))
					}))))
	}),
	Reading: "The first conjunct concerns every finite Galois extension of K inside " +
		"M. The second uses the cochains of the Galois group of the separable closure " +
		"inside an algebraically closed M that are seen at a finite level. By TsenTheorem " +
		"and QuasiClosedFiniteExtension the hypothesis holds for a field finite over the " +
		"rational functions in one variable over an algebraically closed field.",
})}

// galoisGroupFinite — the Galois group of a finite Galois extension is
// finite.
var galoisGroupFinite = galoisGroupFiniteThm{family.Add(registry.ProofEntry{
	Name: "galoisGroupFinite",
	Key:  "prop_ebedbb942aebec8a",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subfield(M, L)",
			"K ⊆ L",
			"galois_over(M, K, L)",
		},
		Conclusion: "finite(galois_group(M, K, L).carrier)",
	}, func(a *Argument, M field.FieldFact[on.M], K, L *Expr[Set[A]], given Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		a.Show(
			"a finite extension has finitely many automorphisms",
			By(
				given,
				galois_correspondence.GaloisOverDef.At(ambient, K, L),
				field_automorphism.GaloisGroupCarrier.At(ambient, K, L),
				field_automorphism.AutomorphismsBound.Read(M).At(K, L)))
	}),
})}

// unitsModuleRecords — the units of a subset E of a field, as an integer
// module, are the nonzero members of E under the field product with zero the
// field's one, and restricting them to the nonzero members of L gives the
// units of L.
var unitsModuleRecords = unitsModuleRecordsThm{family.Add(registry.ProofEntry{
	Name: "unitsModuleRecords",
	Key:  "prop_57050efd796cb7fb",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). ∀E L:set(A).",
		Conclusion: "«units»(E).carrier = E ∖ {M.zero} ∧ " +
			"«units»(E).add = M.mul ∧ " +
			"«units»(E).zero = M.one ∧ " +
			"restrict_module(«units»(E), L ∖ {M.zero}) = «units»(L)",
		Abbrev: Abbrev{
			{Name: "units", Text: "λX:set(A). group_integer_module(field_units(restrict_field(M, X)))"},
		},
	}, func(a *Argument, M *Expr[FieldOps[A]], E, L *Expr[Set[A]]) {
		a.Show(
			"the unit group of a restricted field has the field's product, one and inverse",
			Simp(
				Fwd(tate_module.GroupIntegerModuleDef),
				Fwd(field.FieldUnitsDef),
				Fwd(field.RestrictFieldDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(field.FieldCarrierDef),
				Fwd(field.FieldZeroDef),
				Fwd(field.FieldMulDef),
				Fwd(field.FieldOneDef),
				Fwd(field.FieldInvDef)),
			Basic())
	}),
})}

// galoisUnitNormSurjective — for a finite Galois extension L of a
// quasi-algebraically closed K, the norm of Gal(L/K) on the units of L has the
// invariant units as its image, and these are the nonzero members of K.
var galoisUnitNormSurjective = galoisUnitNormSurjectiveThm{family.Add(registry.ProofEntry{
	Name: "galoisUnitNormSurjective",
	Key:  "prop_a3b6362904e2a424",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A).",
		Hypotheses: []string{
			"subfield(M,K)", "subfield(M,L)", "K ⊆ L", "galois_over(M,K,L)",
			"quasi_closed_field(restrict_field(M,K))",
		},
		Conclusion: "image(group_module_norm(galois_group(M,K,L), «U», permutation_map), «U».carrier) = " +
			"group_invariants(galois_group(M,K,L), «U».carrier, permutation_map) ∧ " +
			"group_invariants(galois_group(M,K,L), «U».carrier, permutation_map) = K ∖ {M.zero}",
		Abbrev: Abbrev{
			{Name: "U", Text: "group_integer_module(field_units(restrict_field(M,L)))"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K, L *Expr[Set[A]], given Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		top := a.TermAs[FieldOps[A]]("restrict_field(M,L)")
		G := a.TermAs[group.GroupOps[Permutation[A]]]("galois_group(M,K,L)")
		U := a.TermAs[ModuleOps[Int, A]]("«U»")
		act := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
		finite := a.Have(
			"the Galois extension is finite",
			"finite_extension(M,K,L)",
			By(given, galois_correspondence.GaloisOverDef.At(ambient, K, L)))
		topOps := a.Have(
			"the restriction has carrier L and zero of M",
			"restrict_field(M,L).carrier = L ∧ restrict_field(M,L).zero = M.zero",
			Simp(Fwd(field.RestrictFieldDef), Fwd(field.FieldCarrierDef), Fwd(field.FieldZeroDef)),
			Basic())
		topFinite := a.Have(
			"K and L form the same finite extension inside the restricted field",
			"field_on(restrict_field(M,L)) ∧ "+
				"subfield(restrict_field(M,L),K) ∧ "+
				"finite_extension(restrict_field(M,L),K,restrict_field(M,L).carrier)",
			By(
				Normalized,
				M,
				given,
				finite,
				topOps,
				field.SubfieldFieldOn.At(ambient, L),
				field.SubfieldRestrict.At(ambient, L, K),
				field.RestrictFieldRecords.At(ambient, L, K),
				field.RestrictFieldRecords.At(ambient, L, L),
				field_extension.FiniteExtensionDef.At(top, K, L),
				field_extension.FiniteExtensionDef.At(ambient, K, L)))
		unitOps := a.Have(
			"the module is the multiplicative group of the nonzero elements of L",
			"«U».carrier = L ∖ {M.zero} ∧ «U».add = M.mul ∧ «U».zero = M.one",
			By(At(unitsModuleRecords, ambient, L, L)))
		groupCarrier := a.Have(
			"the Galois group carrier is the automorphism set",
			"galois_group(M,K,L).carrier = field_automorphisms(M,K,L)",
			By(field_automorphism.GaloisGroupCarrier.At(ambient, K, L)))
		fixed := a.Have(
			"the Galois automorphisms fix exactly K",
			"fixed_field(L, field_automorphisms(M,K,L)) = K",
			By(given, finite, galois_correspondence.GaloisIffFixed.Read(M).At(K, L)))
		invariants := a.Have(
			"the invariant units are the nonzero elements of K",
			"group_invariants(galois_group(M,K,L), «U».carrier, permutation_map) = K ∖ {M.zero}",
			CalcEq(
				Leg(
					a.TermAs[Set[A]]("fixed_field(L,field_automorphisms(M,K,L)) ∖ {M.zero}"),
					"remove zero from the elements fixed by all the automorphisms",
					Simp(
						Fwd(group_module.GroupInvariantsDef),
						Fwd(field_automorphism.FixedFieldDef),
						Fwd(unitOps),
						Fwd(groupCarrier)),
					BySets()),
				FinalLeg(
					"the fixed field is K",
					fixed.Rw(),
					Basic())))
		formula := a.Have(
			"on L the module norm is the field norm and lies in K",
			Statement{
				Binders: "∀x:A.",
				Hypotheses: []string{
					"x ∈ L",
				},
				Conclusion: "group_module_norm(galois_group(M, K, L), «U», permutation_map, x) = " +
					"field_norm(restrict_ring(field_ring(M), L), K, x) ∧ " +
					"field_norm(restrict_ring(field_ring(M), L), K, x) ∈ K",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inL := b.Assume()
				b.Show(
					"apply the field norm product formula to the group-module sum",
					By(
						M,
						given,
						inL,
						unitOps,
						groupCarrier,
						group_module.GroupModuleNormDef.At(G, U, act, x),
						galois_correspondence.GaloisNormProduct.Read(M).At(K, L, x)))
			}))
		nonzero := a.Have(
			"the module norm vanishes precisely at zero inside L",
			Statement{
				Binders: "∀x:A.",
				Hypotheses: []string{
					"x ∈ L",
				},
				Conclusion: "group_module_norm(galois_group(M, K, L), «U», permutation_map, x) = M.zero ⇔ " +
					"x = M.zero",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inL := b.Assume()
				b.Show(
					"apply the field norm zero criterion in L",
					By(
						inL,
						formula.At(x),
						topFinite,
						topOps,
						field.RestrictFieldRing.At(ambient, L),
						field_norm.FieldNormZeroIffZero.At(top, K, x)))
			}))
		onto := a.Have(
			"a nonzero scalar is the norm of a nonzero element of L",
			Statement{
				Binders: "∀y:A.",
				Hypotheses: []string{
					"y ∈ K ∖ {M.zero}",
				},
				Conclusion: "∃x:A. " +
					"    x ∈ «U».carrier ∧ group_module_norm(galois_group(M, K, L), «U», permutation_map, x) = y",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[A]("y")
				value := b.Assume()
				yIn := b.Have(
					"the nonzero scalar belongs to K",
					"y ∈ K",
					BySets(value))
				x, preimage := b.ObtainAs[A](
					"take a preimage under the field norm",
					"∃x:A. x ∈ L ∧ field_norm(restrict_ring(field_ring(M),L),K,x) = y",
					By(given, finite, yIn, quasi_closed_field.QuasiClosedNormSurjective.Read(M).At(K, L, y)),
					Named("x"))
				b.Take(x)
				b.Show(
					"the preimage is a unit and has the chosen module norm",
					BySets(value, preimage, formula.At(x), nonzero.At(x)))
			}))
		maps := a.Have(
			"the norm sends every unit to a nonzero scalar",
			Statement{
				Binders: "∀x:A.",
				Hypotheses: []string{
					"x ∈ «U».carrier",
				},
				Conclusion: "group_module_norm(galois_group(M, K, L), «U», permutation_map, x) ∈ K ∖ {M.zero}",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inUnits := b.Assume()
				b.Show(
					"a unit's norm lies in K and is nonzero",
					BySets(inUnits, formula.At(x), nonzero.At(x)))
			}))
		a.Show(
			"identify the norm image and the invariant units",
			SplitConjAll(
				Case(
					"the image of the norm is the invariant units",
					invariants.Rw(),
					BySets(onto, maps)),
				Case(
					"the invariant units are K minus zero",
					By(invariants))))
	}),
})}

// cyclicGaloisSecondVanishing — the units of a cyclic Galois extension of a
// quasi-algebraically closed field have no second cohomology, the norm being
// onto the units of the base.
var cyclicGaloisSecondVanishing = cyclicGaloisSecondVanishingThm{family.Add(registry.ProofEntry{
	Name: "cyclicGaloisSecondVanishing",
	Key:  "prop_345b524b46e5b6ee",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A). ∀s:permutation(A).",
		Hypotheses: []string{
			"subfield(M,K)",
			"subfield(M,L)",
			"K ⊆ L",
			"galois_over(M,K,L)",
			"quasi_closed_field(restrict_field(M,K))",
			"s ∈ galois_group(M,K,L).carrier",
			"galois_group(M,K,L).carrier = cyclic_subgroup(galois_group(M,K,L),s)",
		},
		Conclusion: "cocycles(«C»,2) = coboundaries(«C»,2)",
		Abbrev: Abbrev{
			{Name: "U", Text: "group_integer_module(field_units(restrict_field(M,L)))"},
			{Name: "I", Text: "group_invariants(galois_group(M,K,L), «U».carrier, permutation_map)"},
			{Name: "N", Text: "image(group_module_norm(galois_group(M,K,L), «U», permutation_map), " +
				"    «U».carrier)"},
			{Name: "C", Text: "group_cochain_complex(int_ring, galois_group(M,K,L), «U», permutation_map)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, L *Expr[Set[A]],
		s *Expr[Permutation[A]],
		given Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("M")
		Z := a.TermAs[RingOps[Int]]("int_ring")
		G := a.TermAs[group.GroupOps[Permutation[A]]]("galois_group(M,K,L)")
		U := a.TermAs[ModuleOps[Int, A]]("«U»")
		act := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
		coefficient := a.Have(
			"the units of L are a module of its Galois group",
			"group_module(int_ring, galois_group(M,K,L), «U», permutation_map)",
			By(M, given, At(UnitsGaloisModule, ambient, K, L)))
		finite := a.Have(
			"the Galois group is finite",
			"finite(galois_group(M,K,L).carrier)",
			By(M, given, At(galoisGroupFinite, ambient, K, L)))
		norm := a.Have(
			"the norms are exactly the invariant units of K",
			"«N» = «I» ∧ «I» = K ∖ {M.zero}",
			By(M, given, At(galoisUnitNormSurjective, ambient, K, L)))
		a.Show(
			"each degree-two cocycle is a coboundary",
			By(
				given,
				coefficient,
				finite,
				norm,
				finite_group_cohomology.CyclicSecondVanishing.At(Z, G, U, act, s)))
	}),
})}

// galoisSubgroupField — Every subgroup of the Galois group is the
// Galois group over its fixed field, which is again quasi-algebraically closed.
var galoisSubgroupField = galoisSubgroupFieldThm{family.Add(registry.ProofEntry{
	Name: "galoisSubgroupField",
	Key:  "prop_2c270d86c3ed5a79",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A). ∀H:set(permutation(A)).",
		Hypotheses: []string{
			"subfield(M,K)", "subfield(M,L)", "K ⊆ L", "galois_over(M,K,L)",
			"quasi_closed_field(restrict_field(M,K))", "subgroup(galois_group(M,K,L),H)",
		},
		Conclusion: "subfield(M,fixed_field(L,H)) ∧ " +
			"K ⊆ fixed_field(L,H) ∧ " +
			"fixed_field(L,H) ⊆ L ∧ " +
			"galois_over(M,fixed_field(L,H),L) ∧ " +
			"quasi_closed_field(restrict_field(M,fixed_field(L,H))) ∧ " +
			"restrict_group(galois_group(M,K,L),H) = galois_group(M,fixed_field(L,H),L)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, L *Expr[Set[A]],
		H *Expr[Set[Permutation[A]]],
		given Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("M")
		E := a.TermAs[Set[A]]("fixed_field(L,H)")
		finite := a.Have(
			"the original extension is finite",
			"finite_extension(M,K,L)",
			By(given, galois_correspondence.GaloisOverDef.At(ambient, K, L)))
		fixed := a.Have(
			"the fixed field lies between K and L, and its automorphism set is H",
			"subfield(M,fixed_field(L,H)) ∧ "+
				"K ⊆ fixed_field(L,H) ∧ "+
				"fixed_field(L,H) ⊆ L ∧ "+
				"field_automorphisms(M,fixed_field(L,H),L) = H",
			By(given, finite, galois_correspondence.CorrespondenceAutomorphisms.Read(M).At(K, L, H)))
		middle := a.Have(
			"the fixed field is finite over K and L is Galois over the fixed field",
			"finite_extension(M,K,fixed_field(L,H)) ∧ galois_over(M,fixed_field(L,H),L)",
			By(
				given,
				finite,
				fixed,
				field_extension.TowerFinite.Read(M).At(K, E, L),
				galois_correspondence.GaloisTower.Read(M).At(K, E, L)))
		quasi := a.Have(
			"the fixed field is quasi-algebraically closed",
			"quasi_closed_field(restrict_field(M,fixed_field(L,H)))",
			By(given, fixed, middle, quasi_closed_field.QuasiClosedFiniteExtension.Read(M).At(K, E)))
		groups := a.Have(
			"the subgroup and the Galois group over the fixed field have the same operations and carrier",
			"restrict_group(galois_group(M,K,L),H) = galois_group(M,fixed_field(L,H),L)",
			Simp(Fwd(field_automorphism.GaloisGroupDef), Fwd(group.RestrictGroupDef)),
			By(Normalized, fixed))
		a.Show(
			"the fixed field has all the required properties",
			By(fixed, middle, quasi, groups))
	}),
})}

// galoisQuotientActsByRestriction — For a normal intermediate field E,
// the quotient of Gal(L/K) by Gal(L/E) acts on the units of E through
// the canonical isomorphism with Gal(E/K).
var galoisQuotientActsByRestriction = galoisQuotientActsByRestrictionThm{family.Add(registry.ProofEntry{
	Name: "galoisQuotientActsByRestriction",
	Key:  "prop_e6095101ed1f3348",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K E L:set(A).",
		Hypotheses: []string{
			"subfield(M,K)", "subfield(M,E)", "subfield(M,L)", "K ⊆ E", "E ⊆ L",
			"galois_over(M,K,L)", "normal_over(M,K,E)",
		},
		Conclusion: "galois_over(M,K,E) ∧ " +
			"«invariantUnits» = «unitsE» ∧ " +
			"group_isomorphism(«quotient»,galois_group(M,K,E),«induced») ∧ " +
			"(∀s:set(permutation(A)). ∀x:A. " +
			"    s ∈ «quotient».carrier ∧ x ∈ E ⇒ " +
			"    coset_action(permutation_map,s,x) = permutation_map(«induced»(s),x))",
		Abbrev: Abbrev{
			{Name: "quotient", Text: "quotient_group(galois_group(M,K,L),field_automorphisms(M,E,L))"},
			{Name: "restriction", Text: "λp:permutation(A). permutation_restrict(E,p)"},
			{Name: "induced", Text: "induced_map(«restriction»)"},
			{Name: "unitsE", Text: "group_integer_module(field_units(restrict_field(M,E)))"},
			{Name: "unitsL", Text: "group_integer_module(field_units(restrict_field(M,L)))"},
			{Name: "invariants", Text: "group_invariants( " +
				"    galois_group(M,E,L),«unitsL».carrier,permutation_map)"},
			{Name: "invariantUnits", Text: "restrict_module(«unitsL»,«invariants»)"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K, E, L *Expr[Set[A]], given Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		H := a.TermAs[Set[Permutation[A]]]("field_automorphisms(M,E,L)")
		groupOn := field_automorphism.GaloisGroupOn.Read(M).At(K, L)
		quotient := a.Conjuncts(
			GroupPremises(given, galois_correspondence.QuotientGalois.Read(M).At(K, E, L)),
			"E is Galois over K",
			"restriction to E induces an isomorphism of the quotient onto Gal(E/K)")
		tower, iso := quotient[0], quotient[1]
		finite := a.Have(
			"E is finite over K, being Galois over K",
			"finite_extension(M,K,E)",
			By(tower, galois_correspondence.GaloisOverDef.At(ambient, K, E)))
		grp := a.Have(
			"the large Galois group is a group and H is its normal subgroup",
			"group_on(galois_group(M,K,L)) ∧ normal_subgroup(galois_group(M,K,L),field_automorphisms(M,E,L))",
			By(given, groupOn, galois_correspondence.NormalIffNormalSubgroup.Read(M).At(K, E, L)))
		grpFacts := a.Conjuncts(
			grp,
			"the large Galois group is a group",
			"H is normal")
		sub := a.Have(
			"H is a subgroup and lies within the carrier of the large group",
			"subgroup(galois_group(M,K,L),field_automorphisms(M,E,L)) ∧ "+
				"field_automorphisms(M,E,L) ⊆ galois_group(M,K,L).carrier",
			By(grpFacts[1], group.NormalSubgroupSubgroup, group.SubgroupSubset))
		fixed := a.Have(
			"the automorphisms in H fix exactly E",
			"fixed_field(L,field_automorphisms(M,E,L)) = E",
			By(given, galois_correspondence.CorrespondenceFixed.Read(M).At(K, E, L)))
		units := a.Conjuncts(
			At(unitsModuleRecords, ambient, L, E),
			"the units of L are its nonzero members",
			"the units of L add by the field product",
			"the zero of the units of L is one",
			"the units of L restricted to the nonzero members of E are the units of E")
		unitCarrier := units[0]
		hCarrier := a.Have(
			"the automorphisms over E are the carrier of their Galois group",
			"galois_group(M,E,L).carrier = field_automorphisms(M,E,L)",
			By(field_automorphism.GaloisGroupCarrier.At(ambient, E, L)))
		invariants := a.Have(
			"the H-invariant units are exactly the nonzero elements of E",
			"«invariants» = E ∖ {M.zero}",
			CalcEq(
				Leg(
					a.TermAs[Set[A]]("fixed_field(L,field_automorphisms(M,E,L)) ∖ {M.zero}"),
					"remove zero from the elements fixed by H",
					Simp(
						Fwd(group_module.GroupInvariantsDef),
						Fwd(field_automorphism.FixedFieldDef),
						Fwd(unitCarrier),
						Fwd(hCarrier)),
					BySets()),
				FinalLeg(
					"the fixed field of H is E",
					fixed.Rw(),
					Basic())))
		coefficients := a.Have(
			"the invariant coefficient module has the operations and carrier of the units of E",
			"«invariantUnits» = «unitsE»",
			By(invariants, units[3]))
		quotCarrier := a.Have(
			"the quotient carrier is the set of the left cosets of H",
			"«quotient».carrier = "+
				"left_cosets(galois_group(M,K,L).mul,galois_group(M,K,L).carrier,field_automorphisms(M,E,L))",
			Simp(Fwd(quotient_group.QuotientGroupDef)),
			Basic())
		agree := a.Have(
			"a coset acts on E through the induced restriction",
			Statement{
				Binders: "∀s:set(permutation(A)). ∀x:A.",
				Hypotheses: []string{
					"s ∈ «quotient».carrier",
					"x ∈ E",
				},
				Conclusion: "coset_action(permutation_map, s, x) = permutation_map(«induced»(s), x)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Set[Permutation[A]]]("s")
				b.FixAs[A]("x")
				inSets := b.Assume()
				p, found := b.ObtainAs[Permutation[A]](
					"write s as the coset of a member of Gal(L/K)",
					"∃p:permutation(A). "+
						"    s = left_coset(galois_group(M,K,L).mul,p,field_automorphisms(M,E,L)) ∧ "+
						"    p ∈ galois_group(M,K,L).carrier",
					By(inSets, quotCarrier, sub, quotient_group.InLeftCosets.Read(grpFacts[0]).At(H, s)),
					Named("p"))
				contains := b.Have(
					"the coset contains p",
					"p ∈ s",
					By(Normalized, found, sub, group.InOwnLeftCosetOn.Read(grpFacts[0]).AsFact().At(p, H)))
				contained := b.Have(
					"the coset lies in the group",
					"s ⊆ galois_group(M,K,L).carrier",
					By(Normalized, found, sub, group.LeftCosetIn.Read(grpFacts[0]).AsFact().At(p, H)))
				rep := b.TermAs[Permutation[A]]("εr:permutation(A). r ∈ s")
				chosen := b.Have(
					"the chosen representative belongs to the coset",
					"(εr:permutation(A). r ∈ s) ∈ s",
					By(HilbertDenoted, contains))
				chosenAut := b.Have(
					"the representative is a K-automorphism of L",
					"(εr:permutation(A). r ∈ s) ∈ field_automorphisms(M,K,L)",
					BySets(contained, chosen))
				b.Show(
					"the coset action and the induced map both evaluate at the chosen "+
						"member of the coset, which agrees with its restriction on E",
					Simp(Fwd(group_module.CosetActionDef), Fwd(equivalence.InducedMapDef)),
					By(
						inSets,
						given,
						finite,
						chosenAut,
						galois_correspondence.RestrictionAutomorphism.Read(M).At(K, E, L, rep)))
			}))
		a.Show(
			"assemble the quotient identification and action",
			By(tower, coefficients, iso, agree))
	}),
})}

// cyclicGaloisQuotientSecondVanishing — for a normal intermediate field E of
// a finite Galois extension L of a quasi-algebraically closed K, a cyclic
// quotient of Gal(L/K) by Gal(L/E) has no second cohomology with values in the
// units of L that Gal(L/E) fixes.
var cyclicGaloisQuotientSecondVanishing = cyclicGaloisQuotientSecondVanishingThm{family.Add(registry.ProofEntry{
	Name: "cyclicGaloisQuotientSecondVanishing",
	Key:  "prop_717839b337f34402",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K E L:set(A). ∀s:set(permutation(A)).",
		Hypotheses: []string{
			"subfield(M,K)", "subfield(M,E)", "subfield(M,L)", "K ⊆ E", "E ⊆ L",
			"galois_over(M,K,L)", "normal_over(M,K,E)", "quasi_closed_field(restrict_field(M,K))",
			"group_module(int_ring,«quotient»,«invariantUnits»,coset_action(permutation_map))",
			"s ∈ «quotient».carrier", "«quotient».carrier = cyclic_subgroup(«quotient»,s)",
		},
		Conclusion: "cocycles(«cochains»,2) = coboundaries(«cochains»,2)",
		Abbrev: Abbrev{
			{Name: "quotient", Text: "quotient_group(galois_group(M,K,L),field_automorphisms(M,E,L))"},
			{Name: "induced", Text: "induced_map(λp:permutation(A). permutation_restrict(E,p))"},
			{Name: "unitsE", Text: "group_integer_module(field_units(restrict_field(M,E)))"},
			{Name: "unitsL", Text: "group_integer_module(field_units(restrict_field(M,L)))"},
			{Name: "invariantUnits", Text: "restrict_module(«unitsL», " +
				"    group_invariants(galois_group(M,E,L),«unitsL».carrier,permutation_map))"},
			{Name: "quotientNorm", Text: "group_module_norm(«quotient»,«invariantUnits»,coset_action( " +
				"        permutation_map))"},
			{Name: "smallNorm", Text: "group_module_norm(galois_group(M,K,E),«unitsE»,permutation_map)"},
			{Name: "quotientFixed", Text: "group_invariants( " +
				"    «quotient»,«invariantUnits».carrier,coset_action(permutation_map))"},
			{Name: "smallFixed", Text: "group_invariants( " +
				"    galois_group(M,K,E),«unitsE».carrier,permutation_map)"},
			{Name: "cochains", Text: "group_cochain_complex( " +
				"    int_ring,«quotient»,«invariantUnits»,coset_action(permutation_map))"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, E, L *Expr[Set[A]],
		s *Expr[Set[Permutation[A]]],
		given Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("M")
		Z := a.TermAs[RingOps[Int]]("int_ring")
		J := a.TermAs[group.GroupOps[Permutation[A]]]("galois_group(M,K,E)")
		Q := a.TermAs[group.GroupOps[Set[Permutation[A]]]]("«quotient»")
		U := a.TermAs[ModuleOps[Int, A]]("«unitsE»")
		V := a.TermAs[ModuleOps[Int, A]]("«invariantUnits»")
		act := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
		qAct := a.TermAs[Fun2[Set[Permutation[A]], A, A]]("coset_action(permutation_map)")
		q := a.TermAs[Fun[Set[Permutation[A]], Permutation[A]]]("«induced»")
		car := a.TermAs[Set[A]]("«unitsE».carrier")
		cosets := a.TermAs[Set[Set[Permutation[A]]]]("«quotient».carrier")
		image := a.Have(
			"the quotient acts as the Galois group of E over K on the units of E",
			"galois_over(M,K,E) ∧ "+
				"«invariantUnits» = «unitsE» ∧ "+
				"group_isomorphism(«quotient»,galois_group(M,K,E),«induced») ∧ "+
				"(∀t:set(permutation(A)). ∀x:A. "+
				"    t ∈ «quotient».carrier ∧ x ∈ E ⇒ "+
				"    coset_action(permutation_map,t,x) = permutation_map(«induced»(t),x))",
			By(M, given, At(galoisQuotientActsByRestriction, ambient, K, E, L)))
		basis := a.Have(
			"the quotient enumerates the small Galois group bijectively",
			"injective_on(«quotient».carrier,«induced») ∧ "+
				"image(«induced»,«quotient».carrier) = galois_group(M,K,E).carrier",
			By(image, group_homomorphism.GroupIsomorphismDef.At(Q, J, q)))
		baseIn := a.Have(
			"K lies in L through the intermediate field E",
			"K ⊆ L",
			BySets(given))
		largeFinite := a.Have(
			"the large Galois group is finite",
			"finite(galois_group(M,K,L).carrier)",
			By(M, given, baseIn, At(galoisGroupFinite, ambient, K, L)))
		finite := a.Have(
			"the quotient group is finite",
			"finite(«quotient».carrier)",
			Simp(Fwd(quotient_group.QuotientGroupDef)),
			By(
				largeFinite,
				quotient_group.LeftCosetsFinite.At(
					a.TermAs[Op[Permutation[A]]]("galois_group(M,K,L).mul"),
					a.TermAs[Set[Permutation[A]]]("galois_group(M,K,L).carrier"),
					a.TermAs[Set[Permutation[A]]]("field_automorphisms(M,E,L)"))))
		unitCarrier := a.Have(
			"the coefficient carrier is the nonzero elements of E",
			"«unitsE».carrier = E ∖ {M.zero}",
			By(At(unitsModuleRecords, ambient, E, E)))
		actsOnUnits := a.Have(
			"the units of E are a module for its K-automorphisms",
			"group_module(int_ring,galois_group(M,K,E),«unitsE»,permutation_map)",
			By(M, given, At(UnitsGaloisModule, ambient, K, E)))
		moduleOn := a.Have(
			"the units of E form an integer module",
			"module_on(int_ring,«unitsE»)",
			By(actsOnUnits, group_module.GroupModuleDef.At(Z, J, U, act)))
		action := a.Have(
			"the small Galois group acts on the units of E",
			"group_action(galois_group(M,K,E),«unitsE».carrier,permutation_map)",
			By(actsOnUnits, group_module.GroupModuleDef.At(Z, J, U, act)))
		points := a.Have(
			"each small Galois automorphism is the image of a coset in the quotient",
			Statement{
				Binders: "∀p:permutation(A).",
				Hypotheses: []string{
					"p ∈ galois_group(M, K, E).carrier",
				},
				Conclusion: "∃t:set(permutation(A)). t ∈ «quotient».carrier ∧ «induced»(t) = p",
			},
			BySets(basis))
		values := a.Have(
			"the quotient action agrees with the small Galois action on units",
			"∀x:A. "+
				"    x ∈ «unitsE».carrier ⇒ "+
				"    ∀t:set(permutation(A)). "+
				"        t ∈ «quotient».carrier ⇒ "+
				"        coset_action(permutation_map,t,x) = permutation_map(«induced»(t),x)",
			BySets(image, unitCarrier))
		fixed := a.Have(
			"the invariant units of the quotient are also those of the small Galois group",
			"«quotientFixed» = «smallFixed»",
			Derive(func(b *Argument) {
				units := b.Have(
					"the two groups act on the same coefficient carrier",
					"«invariantUnits».carrier = «unitsE».carrier",
					By(Normalized, image))
				subsets := b.Have(
					"the image of every quotient member lies in the small Galois group",
					"∀t:set(permutation(A)). t ∈ «quotient».carrier ⇒ «induced»(t) ∈ galois_group(M,K,E).carrier",
					BySets(basis))
				b.Show(
					"a member is fixed by every coset exactly when fixed by every small automorphism",
					Simp(Fwd(group_module.GroupInvariantsDef), Fwd(units)),
					BySets(points, subsets, values))
			}))
		norms := a.Have(
			"the quotient norm and the small Galois norm agree on the unit carrier",
			"∀x:A. x ∈ «unitsE».carrier ⇒ «quotientNorm»(x) = «smallNorm»(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				f := b.TermAs[Fun[Permutation[A], A]]("λp:permutation(A). permutation_map(p,x)")
				left := b.TermAs[Fun[Set[Permutation[A]], A]](
					"λt:set(permutation(A)). coset_action(permutation_map,t,x)")
				right := b.TermAs[Fun[Set[Permutation[A]], A]](
					"λt:set(permutation(A)). permutation_map(«induced»(t),x)")
				add := b.TermAs[Op[A]]("«unitsE».add")
				zero := b.TermAs[A]("«unitsE».zero")
				inUnits := b.Have(
					"each small conjugate stays in the unit group",
					"∀p:permutation(A). p ∈ galois_group(M,K,E).carrier ⇒ permutation_map(p,x) ∈ «unitsE».carrier",
					By(xIn, group_action.ActIn.Read(action)))
				imageIn := b.Have(
					"for every coset the induced restriction contributes a unit",
					Statement{
						Binders: "∀t:set(permutation(A)).",
						Hypotheses: []string{
							"t ∈ «quotient».carrier",
						},
						Conclusion: "permutation_map(«induced»(t), x) ∈ «unitsE».carrier",
					},
					BySets(basis, inUnits))
				ops := b.Have(
					"the quotient coefficient module has the same addition and zero",
					"«invariantUnits».add = «unitsE».add ∧ «invariantUnits».zero = «unitsE».zero",
					By(image))
				b.Show(
					"reindex the norm by the induced restriction bijection",
					Simp(Fwd(group_module.GroupModuleNormDef), Fwd(ops)),
					By(
						values.At(x),
						xIn,
						basis,
						finite,
						imageIn,
						finite_sum.ModuleSumCongruence.At(add, zero, cosets, left, right),
						finite_sum.ModuleSumImage.Read(module.AddMonoidOn.Read(moduleOn)).At(cosets, q, f)))
			}))
		smallImage := a.Have(
			"the small Galois norm fills its invariants",
			"image(«smallNorm»,«unitsE».carrier) = «smallFixed» ∧ «smallFixed» = K ∖ {M.zero}",
			By(M, given, image, At(galoisUnitNormSurjective, ambient, K, E)))
		carrierEq := a.Have(
			"the quotient and small Galois group use the same coefficient carrier",
			"«invariantUnits».carrier = «unitsE».carrier",
			By(Normalized, image))
		images := a.Have(
			"the norms have the same image on the coefficient carrier",
			"image(«quotientNorm»,«invariantUnits».carrier) = image(«smallNorm»,«unitsE».carrier)",
			By(
				carrierEq,
				norms,
				set_image.ImageCongruence.At(
					a.TermAs[Fun[A, A]]("«quotientNorm»"), a.TermAs[Fun[A, A]]("«smallNorm»"), car)))
		normImage := a.Have(
			"the quotient norm covers its invariant units, which are the units of K",
			"image(«quotientNorm»,«invariantUnits».carrier) = «quotientFixed» ∧ «quotientFixed» = K ∖ {M.zero}",
			By(images, smallImage, fixed))
		a.Show(
			"the cyclic quotient has vanishing second cohomology",
			By(given, finite, normImage, finite_group_cohomology.CyclicSecondVanishing.At(Z, Q, V, qAct, s)))
	}),
})}

// galoisPGroupSecondVanishing — the units of a finite Galois extension of a
// quasi-algebraically closed field whose Galois group is a p-group have no
// second cohomology; by induction on the order of the group.
var galoisPGroupSecondVanishing = galoisPGroupSecondVanishingThm{family.Add(registry.ProofEntry{
	Name: "galoisPGroupSecondVanishing",
	Key:  "prop_e1f12497d5e5e3fc",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A). ∀p:num.",
		Hypotheses: []string{
			"subfield(M,K)", "subfield(M,L)", "K ⊆ L", "galois_over(M,K,L)",
			"quasi_closed_field(restrict_field(M,K))", "nat_prime(p)", "p_group(«Gal»(K),p)",
		},
		Conclusion: "«second»(K)",
		Abbrev: Abbrev{
			{Name: "Gal", Text: "λB:set(A). galois_group(M,B,L)"},
			{Name: "U", Text: "group_integer_module(field_units(restrict_field(M,L)))"},
			{Name: "C", Text: "λB:set(A). group_cochain_complex(int_ring,«Gal»(B),«U»,permutation_map)"},
			{Name: "second", Text: "λB:set(A). cocycles(«C»(B),2) = coboundaries(«C»(B),2)"},
			{Name: "restricted", Text: "λB:set(A). λH:set(permutation(A)). " +
				"    group_cochain_complex(int_ring, restrict_group(«Gal»(B), H), «U», permutation_map)"},
			{Name: "invariants", Text: "λB:set(A). λH:set(permutation(A)). " +
				"    restrict_module(«U», " +
				"        group_invariants(restrict_group(«Gal»(B), H), «U».carrier, permutation_map))"},
			{Name: "quotient", Text: "λB:set(A). λH:set(permutation(A)). " +
				"    group_cochain_complex(int_ring, " +
				"        quotient_group(«Gal»(B), H), " +
				"        «invariants»(B, H), " +
				"        coset_action(permutation_map))"},
			{Name: "quotientActs", Text: "λB:set(A). λH:set(permutation(A)). " +
				"    group_module(int_ring, " +
				"        quotient_group(«Gal»(B), H), " +
				"        «invariants»(B, H), " +
				"        coset_action(permutation_map))"},
			{Name: "quotientSecond", Text: "λB:set(A). λH:set(permutation(A)). " +
				"    cocycles(«quotient»(B, H), 2) = coboundaries(«quotient»(B, H), 2)"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K, L *Expr[Set[A]], p *Expr[Nat], given Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		Z := a.TermAs[RingOps[Int]]("int_ring")
		U := a.TermAs[ModuleOps[Int, A]]("«U»")
		act := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
		induction := a.Have(
			"vanishing for p-groups follows by induction on their order",
			Statement{
				Binders: "∀m:num. ∀B:set(A).",
				Hypotheses: []string{
					"subfield(M,B)", "B ⊆ L", "galois_over(M,B,L)", "quasi_closed_field(restrict_field(M,B))",
					"p_group(«Gal»(B),p)", "card(«Gal»(B).carrier) = m",
				},
				Conclusion: "«second»(B)",
			},
			ByInduction(nat_order.StrongInduction,
				Case(
					"reduce the second cohomology of a finite p-group to a smaller p-group and a cyclic quotient",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("m")
						earlier := b.Assume()
						B := b.FixAs[Set[A]]("B")
						base := b.Assume()
						G := b.TermAs[group.GroupOps[Permutation[A]]]("«Gal»(B)")
						grp := b.Have(
							"the automorphisms of L over B form a finite group",
							"group_on(«Gal»(B)) ∧ finite(«Gal»(B).carrier)",
							By(base, field_automorphism.GaloisGroupOn.Read(M).At(B, L), finite_group.PGroupFinite.At(G, p)))
						pieces := b.Conjuncts(
							grp,
							"the automorphisms are a group",
							"the group is finite")
						grpOn, fin := pieces[0], pieces[1]
						b.Cases(b.Term("1 < card(«Gal»(B).carrier)"))
						b.Otherwise(
							"the group of order one is cyclic",
							func(c *Argument, small Fact) {
								one := c.TermAs[Permutation[A]]("«Gal»(B).one")
								oneIn := c.Have(
									"the group contains its identity",
									"«Gal»(B).one ∈ «Gal»(B).carrier",
									By(group.OneIn.Read(grpOn)))
								size := c.Have(
									"the carrier and the singleton identity have equal size",
									"card({«Gal»(B).one}) = card(«Gal»(B).carrier)",
									ByArith(small, fin, finite_group.CarrierCardPositive.Read(grpOn), cardinality.CardSing.At(one)))
								single := c.Have(
									"the group consists of the identity alone",
									"«Gal»(B).carrier = {«Gal»(B).one}",
									Derive(func(d *Argument) {
										subset := d.Have(
											"the singleton identity lies in the group",
											"{«Gal»(B).one} ⊆ «Gal»(B).carrier",
											BySets(oneIn))
										d.Show(
											"the subset has the full size",
											By(
												fin,
												subset,
												size,
												cardinality.CardSubsetEq.At(
													d.TermAs[Set[Permutation[A]]]("{«Gal»(B).one}"),
													d.TermAs[Set[Permutation[A]]]("«Gal»(B).carrier"))))
									}))
								gen := c.Have(
									"the subgroup generated by the identity is the full group",
									"«Gal»(B).carrier = cyclic_subgroup(«Gal»(B),«Gal»(B).one)",
									BySets(
										grpOn,
										oneIn,
										single,
										cyclic_group.CyclicSubgroupSubgroup.At(G, one),
										group.SubgroupSubset,
										group.SubgroupOne))
								c.Show(
									"the norm removes second cohomology in the cyclic case",
									By(M, given, base, oneIn, gen, At(cyclicGaloisSecondVanishing, ambient, B, L, one)))
							})
						b.When(
							"a larger p-group admits a prime-index normal subgroup",
							func(c *Argument, large Fact) {
								H, picked := c.ObtainAs[Set[Permutation[A]]](
									"choose the normal subgroup of index p",
									"∃H:set(permutation(A)). "+
										"    normal_subgroup(«Gal»(B),H) ∧ "+
										"    p_group(restrict_group(«Gal»(B),H),p) ∧ "+
										"    card(H) < card(«Gal»(B).carrier) ∧ "+
										"    card(quotient_group(«Gal»(B),H).carrier) = p",
									By(given, base, large, sylow.PGroupNormalPrimeQuotient.Read(grpOn).At(p)),
									Named("H"))
								E, ed := c.LetAs[Set[A]]("E", "fixed_field(L,H)")
								Q := c.TermAs[group.GroupOps[Set[Permutation[A]]]]("quotient_group(«Gal»(B),H)")
								two := c.TermAs[Nat]("2")
								fixed := c.Have(
									"H is the Galois group over the quasi-algebraically closed fixed field E",
									"subfield(M,E) ∧ "+
										"B ⊆ E ∧ "+
										"E ⊆ L ∧ "+
										"galois_over(M,E,L) ∧ "+
										"quasi_closed_field(restrict_field(M,E)) ∧ "+
										"restrict_group(«Gal»(B),H) = «Gal»(E)",
									By(
										Normalized,
										ed,
										M,
										given,
										base,
										picked,
										group.NormalSubgroupSubgroup.At(G, H),
										At(galoisSubgroupField, ambient, B, L, H)))
								restrictedCarrier := c.Have(
									"the subgroup record has H as its carrier",
									"restrict_group(«Gal»(B),H).carrier = H",
									Simp(Fwd(group.RestrictGroupDef)),
									Basic())
								hCarrier := c.Have(
									"the group over E has carrier H",
									"«Gal»(E).carrier = H",
									By(Normalized, fixed, restrictedCarrier))
								car := c.Have(
									"the subgroup carrier consists of the automorphisms fixing E",
									"field_automorphisms(M,E,L) = H",
									By(hCarrier, field_automorphism.GaloisGroupCarrier.At(ambient, E, L)))
								normal := c.Have(
									"the normal subgroup makes E normal over B",
									"normal_over(M,B,E)",
									By(
										Normalized,
										given,
										base,
										fixed,
										car,
										picked,
										galois_correspondence.NormalIffNormalSubgroup.Read(M).At(B, E, L)))
								quotient := c.Have(
									"the quotient of prime order is a finite group",
									"group_on(quotient_group(«Gal»(B),H)) ∧ finite(quotient_group(«Gal»(B),H).carrier)",
									By(
										picked,
										grp,
										quotient_group.QuotientGroupOn.At(G, H),
										quotient_group.QuotientGroupDef,
										quotient_group.LeftCosetsFinite.At(
											c.TermAs[Op[Permutation[A]]]("«Gal»(B).mul"),
											c.TermAs[Set[Permutation[A]]]("«Gal»(B).carrier"),
											H)))
								s, generator := c.ObtainAs[Set[Permutation[A]]](
									"choose a generator of the prime-order quotient",
									"∃s:set(permutation(A)). "+
										"    s ∈ quotient_group(«Gal»(B),H).carrier ∧ "+
										"    quotient_group(«Gal»(B),H).carrier = cyclic_subgroup(quotient_group(«Gal»(B),H),s)",
									By(
										given,
										picked,
										quotient,
										cyclic_group.PrimeOrderCyclic.At(Q, p),
										cyclic_group.CyclicGroupDef.At(Q)),
									Named("s"))
								subVanishing := c.Have(
									"H has no cohomology in degrees one and two",
									"∀i:num. 0 < i ∧ i ≤ 2 ⇒ cocycles(«restricted»(B, H), i) = coboundaries(«restricted»(B, H), i)",
									Derive(func(d *Argument) {
										d.FixAs[Nat]("i")
										inRange := d.Assume()
										d.Cases(d.Term("i = 1"))
										d.When(
											"in degree one by Hilbert 90 over E, whose Galois group is H",
											func(e *Argument, one Fact) {
												e.Show(
													"Hilbert 90 over E",
													one.Rw(),
													By(given, fixed, galois_correspondence.GaloisOverDef.At(ambient, E, L), Hilbert90.Read(M).At(E, L)))
											})
										d.Otherwise(
											"in degree two by the induction hypothesis",
											func(e *Argument, notOne Fact) {
												degreeTwo := e.Have(
													"the degree is two",
													"i = 2",
													ByArith(inRange, notOne))
												e.Show(
													"the induction hypothesis at E, whose Galois group H is smaller",
													degreeTwo.Rw(),
													By(base, picked, fixed, hCarrier, earlier.At(e.TermAs[Nat]("card(H)"), E)))
											})
									}))
								inflate := c.Have(
									"by inflation the quotient acts on the units H fixes, and its "+
										"second cohomology vanishes exactly when that of Gal(L/B) does",
									"«quotientActs»(B, H) ∧ («quotientSecond»(B, H) ⇔ «second»(B))",
									By(
										M,
										given,
										picked,
										subVanishing,
										UnitsGaloisModule.At(ambient, B, L),
										inflation_restriction.InflateVanishing.At(Z, G, U, act, H, two)))
								qSecond := c.Have(
									"the norm makes the cyclic quotient's second cohomology vanish",
									"«quotientSecond»(B, H)",
									By(
										M,
										given,
										base,
										fixed,
										car,
										normal,
										generator,
										inflate,
										At(cyclicGaloisQuotientSecondVanishing, ambient, B, E, L, s)))
								c.Show(
									"inflation carries the vanishing to the whole group",
									By(inflate, qSecond))
							})
					}))))
		a.Show(
			"apply the induction at the order of Gal(L/K)",
			By(given, induction.At(a.TermAs[Nat]("card(«Gal»(K).carrier)"), K)))
	}),
})}

// galoisSecondVanishing — the units of a finite Galois extension of a
// quasi-algebraically closed field have no second cohomology; the Sylow
// subgroups detect it.
var galoisSecondVanishing = galoisSecondVanishingThm{family.Add(registry.ProofEntry{
	Name: "galoisSecondVanishing",
	Key:  "prop_93f462566765ffdf",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A).",
		Hypotheses: []string{
			"subfield(M,K)",
			"subfield(M,L)",
			"K ⊆ L",
			"galois_over(M,K,L)",
			"quasi_closed_field(restrict_field(M,K))",
		},
		Conclusion: "cocycles(«C»,2) = coboundaries(«C»,2)",
		Abbrev: Abbrev{
			{Name: "U", Text: "group_integer_module(field_units(restrict_field(M,L)))"},
			{Name: "C", Text: "group_cochain_complex(int_ring,galois_group(M,K,L),«U»,permutation_map)"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K, L *Expr[Set[A]], given Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		Z := a.TermAs[RingOps[Int]]("int_ring")
		G := a.TermAs[group.GroupOps[Permutation[A]]]("galois_group(M,K,L)")
		U := a.TermAs[ModuleOps[Int, A]]("«U»")
		act := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
		finite := a.Have(
			"the large Galois group is finite",
			"finite(galois_group(M,K,L).carrier)",
			By(M, given, At(galoisGroupFinite, ambient, K, L)))
		moduleOn := a.Have(
			"the units form a module for the Galois group",
			"group_module(int_ring,galois_group(M,K,L),«U»,permutation_map)",
			By(M, given, At(UnitsGaloisModule, ambient, K, L)))
		positive := a.Have(
			"degree two is positive",
			"0 < 2",
			ByArith())
		sylows := a.Have(
			"second cohomology vanishes on all the Sylow subgroups",
			Statement{
				Binders: "∀p:num. ∀H:set(permutation(A)).",
				Hypotheses: []string{
					"nat_prime(p)",
					"sylow_subgroup(galois_group(M, K, L), p, H)",
				},
				Conclusion: "cocycles(group_cochain_complex(int_ring, " +
					"        restrict_group(galois_group(M, K, L), H), " +
					"        «U», " +
					"        permutation_map), " +
					"    2) = " +
					"coboundaries(group_cochain_complex(int_ring, " +
					"        restrict_group(galois_group(M, K, L), H), " +
					"        «U», " +
					"        permutation_map), " +
					"    2)",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Nat]("p")
				H := b.FixAs[Set[Permutation[A]]]("H")
				selected := b.Assume()
				isSylow := b.Conjuncts(
					selected,
					"p is prime",
					"H is a Sylow p-subgroup of the Galois group")[1]
				E, ed := b.LetAs[Set[A]]("E", "fixed_field(L,H)")
				fixed := b.Have(
					"H is the group over its quasi-algebraically closed fixed field",
					"subfield(M,E) ∧ "+
						"E ⊆ L ∧ "+
						"galois_over(M,E,L) ∧ "+
						"quasi_closed_field(restrict_field(M,E)) ∧ "+
						"restrict_group(galois_group(M,K,L),H) = galois_group(M,E,L)",
					By(
						Normalized,
						ed,
						M,
						given,
						sylow.SylowSubgroupSubgroup.Read(isSylow),
						At(galoisSubgroupField, ambient, K, L, H)))
				pGroup := b.Have(
					"the Galois group over E is a p-group",
					"p_group(galois_group(M,E,L),p)",
					By(
						Normalized,
						fixed,
						finite_group.PSubgroupPGroup.Read(sylow.SylowSubgroupPSubgroup.Read(isSylow))))
				b.Show(
					"apply vanishing for the Galois p-group over E",
					By(M, given, selected, fixed, pGroup, At(galoisPGroupSecondVanishing, ambient, E, L, p)))
			}))
		a.Show(
			"Sylow subgroups detect vanishing in degree two",
			By(
				moduleOn,
				finite,
				positive,
				sylows,
				finite_group_cohomology.SylowDetectsCohomology.At(Z, G, U, act, a.TermAs[Nat]("2"))))
	}),
})}

// finiteMultiplicativeGaloisVanishes — the units of a finite Galois
// extension of a quasi-algebraically closed field have no cohomology in
// positive degrees; by Tate's criterion from degrees one and two.
var finiteMultiplicativeGaloisVanishes = finiteMultiplicativeGaloisVanishesThm{family.Add(registry.ProofEntry{
	Name: "finiteMultiplicativeGaloisVanishes",
	Key:  "prop_93dcaf6d27820fa2",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A). ∀n:num.",
		Hypotheses: []string{
			"subfield(M,K)", "subfield(M,L)", "K ⊆ L", "galois_over(M,K,L)",
			"quasi_closed_field(restrict_field(M,K))", "0 < n",
		},
		Conclusion: "cocycles(«C»,n) = coboundaries(«C»,n)",
		Abbrev: Abbrev{
			{Name: "U", Text: "group_integer_module(field_units(restrict_field(M,L)))"},
			{Name: "C", Text: "group_cochain_complex(int_ring,galois_group(M,K,L),«U»,permutation_map)"},
			{Name: "subCochains", Text: "λH:set(permutation(A)). " +
				"    group_cochain_complex(int_ring,restrict_group(galois_group(M,K,L),H),«U»,permutation_map)"},
			{Name: "fixedCochains", Text: "λE:set(A). " +
				"    group_cochain_complex(int_ring,galois_group(M,E,L),«U»,permutation_map)"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K, L *Expr[Set[A]], n *Expr[Nat], given Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		Z := a.TermAs[RingOps[Int]]("int_ring")
		G := a.TermAs[group.GroupOps[Permutation[A]]]("galois_group(M,K,L)")
		U := a.TermAs[ModuleOps[Int, A]]("«U»")
		act := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
		finite := a.Have(
			"the Galois group is finite",
			"finite(galois_group(M,K,L).carrier)",
			By(M, given, At(galoisGroupFinite, ambient, K, L)))
		moduleOn := a.Have(
			"the units form a module for the Galois group",
			"group_module(int_ring,galois_group(M,K,L),«U»,permutation_map)",
			By(M, given, At(UnitsGaloisModule, ambient, K, L)))
		low := a.Have(
			"degrees one and two vanish for each subgroup",
			Statement{
				Binders: "∀H:set(permutation(A)).",
				Hypotheses: []string{
					"subgroup(galois_group(M, K, L), H)",
				},
				Conclusion: "cocycles(«subCochains»(H), 1) = coboundaries(«subCochains»(H), 1) ∧ " +
					"cocycles(«subCochains»(H), 2) = coboundaries(«subCochains»(H), 2)",
			},
			Derive(func(b *Argument) {
				H := b.FixAs[Set[Permutation[A]]]("H")
				isSub := b.Assume()
				E, ed := b.LetAs[Set[A]]("E", "fixed_field(L,H)")
				fixed := b.Have(
					"the subgroup is the Galois group over its quasi-algebraically closed fixed field",
					"subfield(M,E) ∧ "+
						"E ⊆ L ∧ "+
						"galois_over(M,E,L) ∧ "+
						"quasi_closed_field(restrict_field(M,E)) ∧ "+
						"restrict_group(galois_group(M,K,L),H) = galois_group(M,E,L)",
					By(Normalized, ed, M, given, isSub, At(galoisSubgroupField, ambient, K, L, H)))
				degrees := b.Have(
					"Hilbert 90 gives the first vanishing and Sylow detection gives the second",
					"cocycles(«fixedCochains»(E),1) = coboundaries(«fixedCochains»(E),1) ∧ "+
						"cocycles(«fixedCochains»(E),2) = coboundaries(«fixedCochains»(E),2)",
					By(
						M,
						given,
						fixed,
						galois_correspondence.GaloisOverDef.At(ambient, E, L),
						Hilbert90.Read(M).At(E, L),
						At(galoisSecondVanishing, ambient, E, L)))
				b.Show(
					"read both vanishings on the chosen subgroup",
					By(fixed, degrees))
			}))
		a.Show(
			"Tate's criterion gives vanishing in all positive degrees",
			By(
				given,
				finite,
				moduleOn,
				low,
				finite_group_cohomology.CohomologicallyTrivial.At(Z, G, U, act, n)))
	}),
})}

// unitsLevelVanishing — over a quasi-algebraically closed field K, the units
// of the separable closure fixed above a finite Galois level L have no
// cohomology in positive degrees for the quotient by the automorphisms fixing
// L: the fixed units are the units of L, and the quotient is Gal(L/K) acting
// on them by restriction.
var unitsLevelVanishing = unitsLevelVanishingThm{family.Add(registry.ProofEntry{
	Name: "unitsLevelVanishing",
	Key:  "prop_226f34c129313ab0",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A). ∀m:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"subfield(M, L)",
			"K ⊆ L",
			"galois_over(M, K, L)",
			"quasi_closed_field(restrict_field(M, K))",
		},
		Conclusion: "cocycles(«levelCochains», m + 1) = coboundaries(«levelCochains», m + 1)",
		Abbrev: Abbrev{
			{Name: "H", Text: "field_automorphisms(M, L, separable_closure(M, K))"},
			{Name: "units", Text: "λX:set(A). group_integer_module(field_units(restrict_field(M, X)))"},
			{Name: "fixedUnits", Text: "restrict_module(«units»(separable_closure(M, K)), " +
				"    group_invariants(restrict_group(«G», «H»), " +
				"        «units»(separable_closure(M, K)).carrier, " +
				"        permutation_map))"},
			{Name: "levelCochains", Text: "group_cochain_complex(int_ring, " +
				"    quotient_group(«G», «H»), " +
				"    «fixedUnits», " +
				"    coset_action(permutation_map))"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K, L *Expr[Set[A]], m *Expr[Nat], given Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		Z := a.TermAs[RingOps[Int]]("int_ring")
		Q := a.TermAs[GroupOps[Set[Permutation[A]]]]("quotient_group(«G», «H»)")
		J := a.TermAs[GroupOps[Permutation[A]]]("galois_group(M, K, L)")
		U := a.TermAs[ModuleOps[Int, A]]("«units»(L)")
		largeUnits := a.TermAs[ModuleOps[Int, A]]("«units»(separable_closure(M, K))")
		act := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
		cosetAct := a.TermAs[Fun2[Set[Permutation[A]], A, A]]("coset_action(permutation_map)")
		induced := a.TermAs[Fun[Set[Permutation[A]], Permutation[A]]](
			"induced_map(λp:permutation(A). permutation_restrict(L, p))")
		hypotheses := a.Conjuncts(
			given,
			"M is algebraically closed",
			"K is a subfield",
			"L is a subfield",
			"L contains K",
			"L is Galois over K",
			"K is quasi-algebraically closed")
		closed, subK, subL, contains, galois, quasi :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4], hypotheses[5]
		level := GroupPremises(M, closed, subK, subL, contains, galois)
		closure := a.Have(
			"the separable closure S is a subfield containing K",
			"subfield(M, separable_closure(M, K)) ∧ K ⊆ separable_closure(M, K)",
			By(M, closed, subK, At(separable_closure.SeparableClosureSubfield, ambient, K)))
		finiteNormal := a.Have(
			"L is finite and normal over K",
			"finite_extension(M, K, L) ∧ normal_over(M, K, L)",
			By(galois, galois_correspondence.GaloisOverDef.At(ambient, K, L)))
		inside := a.Have(
			"L lies in the separable closure",
			"L ⊆ separable_closure(M, K)",
			BySets(
				subL,
				galois,
				galois_correspondence.GaloisOverDef.At(ambient, K, L),
				field.SubfieldSubset.At(ambient, L),
				separable_closure.SeparableClosureDef.At(ambient, K)))
		cosets := a.Conjuncts(
			GroupPremises(level, At(separable_closure.FiniteLevelQuotient, ambient, K, L)),
			"H is normal",
			"the quotient is Gal(L/K) through restriction",
			"cosets are read on L")
		largeAction := a.Have(
			"the Galois group of S acts on the units of S",
			"group_module(int_ring, «G», «units»(separable_closure(M, K)), permutation_map)",
			By(M, closure, At(UnitsGaloisModule, ambient, K, S)))
		quotientModule := a.Conjuncts(
			GroupPremises(level, largeAction, At(LevelQuotientModule, ambient, K, L, Z, largeUnits, act)),
			"the quotient acts on the fixed units",
			"the projection is a homomorphism",
			"the projection is onto",
			"the fixed units lie in the units of S",
			"the Galois group acts through the quotient")[0]
		fixedField := a.Have(
			"the members of S fixed above L are the members of L",
			"fixed_field(separable_closure(M, K), «H») = L",
			By(
				M,
				closed,
				subK,
				subL,
				contains,
				galois,
				At(separable_closure.FiniteLevelFixedField, ambient, K, L)))
		records := a.Conjuncts(
			At(unitsModuleRecords, ambient, S, L),
			"the units of S are its nonzero members",
			"the units of S add by the field product",
			"the zero of the units of S is one",
			"the units of S restricted to the nonzero members of L are the units of L")
		invariants := a.Have(
			"the units of S fixed above L are the nonzero members of L",
			"group_invariants(restrict_group(«G», «H»), "+
				"    «units»(separable_closure(M, K)).carrier, "+
				"    permutation_map) = "+
				"L ∖ {M.zero}",
			CalcEq(
				Leg(
					a.TermAs[Set[A]]("fixed_field(separable_closure(M, K), «H») ∖ {M.zero}"),
					"the invariants are the nonzero members of S fixed by H",
					Simp(
						Fwd(group_module.GroupInvariantsDef),
						Fwd(field_automorphism.FixedFieldDef),
						Fwd(group.RestrictGroupDef),
						Fwd(group.GroupCarrierDef),
						Fwd(records[0])),
					BySets()),
				FinalLeg(
					"the fixed field above L is L",
					fixedField.Rw(),
					Basic())))
		fixedUnits := a.Have(
			"the fixed units are the units of L",
			"«fixedUnits» = «units»(L)",
			By(invariants, records[3]))
		levelAction := a.Have(
			"Gal(L/K) acts on the units of L",
			"group_module(int_ring, galois_group(M, K, L), «units»(L), permutation_map)",
			By(M, subL, At(UnitsGaloisModule, ambient, K, L)))
		agree := a.Have(
			"a coset acts on a unit of L as its restriction to L",
			Statement{
				Binders:    "∀s:set(permutation(A)). ∀x:A.",
				Hypotheses: []string{"s ∈ quotient_group(«G», «H»).carrier", "x ∈ «units»(L).carrier"},
				Conclusion: "coset_action(permutation_map, s, x) = " +
					"permutation_map(induced_map(λp:permutation(A). permutation_restrict(L, p), s), x)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Set[Permutation[A]]]("s")
				b.FixAs[A]("x")
				members := b.Assume()
				groupOn := b.Have(
					"the Galois group of S over K is a group",
					"group_on(«G»)",
					By(field_automorphism.GaloisGroupOn.Read(M).At(K, S)))
				within := b.Have(
					"H lies in the Galois group of S over K",
					"«H» ⊆ «G».carrier",
					By(
						contains,
						field_automorphism.GaloisGroupCarrier.At(ambient, K, S),
						field_automorphism.AutomorphismsAntitone.Read(M).At(K, L, S)))
				g, coset := b.ObtainAs[Permutation[A]](
					"s is the coset of an automorphism g",
					"∃g:permutation(A). s = left_coset(«G».mul, g, «H») ∧ g ∈ «G».carrier",
					By(
						members,
						within,
						quotient_group.QuotientGroupDef,
						quotient_group.InLeftCosets.Read(groupOn).At(b.TermAs[Set[Permutation[A]]]("«H»"), s)),
					Named("g"))
				subgroup := b.Have(
					"H is a subgroup",
					"subgroup(«G», «H»)",
					By(cosets[0], group.NormalSubgroupSubgroup))
				nonempty := b.Have(
					"g lies in s",
					"g ∈ s",
					By(
						Normalized,
						coset,
						subgroup,
						group.InOwnLeftCosetOn.Read(groupOn).AsFact().At(g, b.TermAs[Set[Permutation[A]]]("«H»"))))
				sInside := b.Have(
					"s lies in the Galois group of S over K",
					"s ⊆ «G».carrier",
					By(
						Normalized,
						coset,
						within,
						group.LeftCosetIn.Read(groupOn).AsFact().At(g, b.TermAs[Set[Permutation[A]]]("«H»"))))
				rep := b.TermAs[Permutation[A]]("εp:permutation(A). p ∈ s")
				chosen := b.Have(
					"the chosen representative lies in s",
					"(εp:permutation(A). p ∈ s) ∈ s",
					By(HilbertDenoted, nonempty))
				automorphism := b.Have(
					"the representative is an automorphism of S over K",
					"(εp:permutation(A). p ∈ s) ∈ field_automorphisms(M, K, separable_closure(M, K))",
					BySets(sInside, chosen))
				inL := b.Have(
					"x is a member of L",
					"x ∈ L",
					BySets(members))
				b.Show(
					"both apply the representative, which agrees with its restriction on L",
					Simp(Fwd(group_module.CosetActionDef), Fwd(equivalence.InducedMapDef)),
					By(
						subK,
						subL,
						closure,
						contains,
						inside,
						finiteNormal,
						automorphism,
						inL,
						galois_correspondence.RestrictionAutomorphism.Read(M).At(K, L, S, rep)))
			}))
		quotientAction := a.Have(
			"the quotient acts on the units of L",
			"group_module(int_ring, quotient_group(«G», «H»), «units»(L), coset_action(permutation_map))",
			By(quotientModule, fixedUnits))
		positive := a.Have(
			"degree m + 1 is positive",
			"0 < m + 1",
			ByArith())
		finite := a.Have(
			"Gal(L/K) has no cohomology with values in the units of L in degree m + 1",
			"cocycles(group_cochain_complex(int_ring, galois_group(M, K, L), «units»(L), permutation_map), "+
				"    m + 1) = "+
				"coboundaries( "+
				"    group_cochain_complex(int_ring, galois_group(M, K, L), «units»(L), permutation_map), m + 1)",
			By(
				M,
				subK,
				subL,
				contains,
				galois,
				quasi,
				positive,
				At(finiteMultiplicativeGaloisVanishes, ambient, K, L, a.TermAs[Nat]("m + 1"))))
		a.Do(fixedUnits.Rw())
		a.Show(
			"the quotient is Gal(L/K) acting on the units of L, which have no cohomology there",
			By(
				quotientAction,
				levelAction,
				cosets[1],
				agree,
				finite,
				At(inflation_restriction.IsomorphicCohomologyVanishes, Z, Q, U, cosetAct, J, act, induced, m)))
	}),
})}
