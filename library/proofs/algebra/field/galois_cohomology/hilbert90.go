package galois_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitsGaloisModule — Each automorphism of L acts on its units and preserves their integer powers.
var UnitsGaloisModule = unitsGaloisModuleThm{family.Add(registry.ProofEntry{
	Name: "UnitsGaloisModule",
	Key:  "prop_7def3d743a02470a",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A).",
		Hypotheses: []string{
			"subfield(M, L)",
		},
		Conclusion: "group_module(int_ring, galois_group(M, K, L), «units», permutation_map)",
		Abbrev: Abbrev{
			{Name: "unitGroup", Text: "field_units(restrict_field(M, L))"},
			{Name: "units", Text: "group_integer_module(«unitGroup»)"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K, L *Expr[Set[A]], subL Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		U := a.TermAs[group.GroupOps[A]]("«unitGroup»")
		groupOn := a.Have(
			"the automorphisms form a group",
			"group_on(galois_group(M, K, L))",
			By(field_automorphism.GaloisGroupOn.Read(M).At(K, L)))
		restricted := a.Have(
			"the restricted operations are a field on L",
			"field_on(restrict_field(M, L))",
			By(subL, field.SubfieldFieldOn.Read(M).At(L)))
		unitGroup := a.Have(
			"the units of L form an abelian group",
			"abelian_group_on(«unitGroup»)",
			By(field.FieldUnitsAbelianGroupOn.Read(restricted)))
		unitOn := abelian_group.GroupOn.Read(unitGroup)
		ops := a.Have(
			"the units are the nonzero members of L under the field product",
			"«unitGroup».carrier = L ∖ {M.zero} ∧ «unitGroup».mul = M.mul",
			Simp(
				Fwd(field.FieldUnitsDef),
				Fwd(field.RestrictFieldDef),
				Fwd(field.FieldCarrierDef),
				Fwd(field.FieldZeroDef),
				Fwd(field.FieldMulDef)),
			Basic())
		unitParts := a.Conjuncts(
			ops,
			"the units are the nonzero members of L",
			"the product is the field product")
		groupOps := a.Have(
			"the Galois group uses composition and the identity permutation",
			"galois_group(M, K, L).mul = (λp:permutation(A). λq:permutation(A). p * q) ∧ "+
				"galois_group(M, K, L).one = permutation_identity",
			Simp(
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(group.RestrictGroupDef),
				Fwd(symmetric_group.PermutationGroupDef)),
			Basic())
		groupParts := a.Conjuncts(
			groupOps,
			"the group product is composition",
			"the identity is the identity permutation")
		member := a.Have(
			"the group carrier consists of automorphisms of L fixing K",
			"galois_group(M, K, L).carrier = field_automorphisms(M, K, L)",
			By(field_automorphism.GaloisGroupCarrier.At(ambient, K, L)))
		homs := a.Have(
			"each automorphism of L acts on its unit group",
			Statement{
				Binders: "∀p:permutation(A).",
				Hypotheses: []string{
					"p ∈ galois_group(M, K, L).carrier",
				},
				Conclusion: "group_homomorphism(«unitGroup», «unitGroup», permutation_map(p))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Permutation[A]]("p")
				inGroup := b.Assume()
				isAuto := b.Have(
					"p is an automorphism",
					"p ∈ field_automorphisms(M, K, L)",
					By(inGroup, member))
				laws := b.Have(
					"p preserves multiplication on L",
					"∀x y:A. x ∈ L ∧ y ∈ L ⇒ permutation_map(p, x * y) = permutation_map(p,x) * permutation_map(p,y)",
					BySets(b.Unfolded(isAuto, field_automorphism.FieldAutomorphismsDef)))
				fixed := b.Have(
					"p fixes the field zero",
					"permutation_map(p, M.zero) = M.zero",
					By(subL, inGroup, member, field_automorphism.AutomorphismFixesUnits.Read(M).At(K, L, p)))
				injective := b.Have(
					"p is one-to-one",
					"∀x y:A. permutation_map(p,x) = permutation_map(p,y) ⇒ x = y",
					BySets(symmetric_group.MapBijective.At(p), functions.InjectiveOnDef, set_basic.InUniv))
				b.Show(
					"on the units p preserves membership and multiplication",
					Simp(Fwd(group_homomorphism.GroupHomomorphism), Fwd(unitParts[0]), Fwd(unitParts[1])),
					BySets(
						unitOn,
						laws,
						isAuto,
						fixed,
						injective,
						field_automorphism.AutomorphismMapsInto.Inst[A]().At(ambient, K, L, p)))
			}))
		maps := a.Have(
			"the automorphisms act linearly on the integer module",
			Statement{
				Binders: "∀p:permutation(A).",
				Hypotheses: []string{
					"p ∈ galois_group(M, K, L).carrier",
				},
				Conclusion: "module_homomorphism(int_ring, «units», «units», permutation_map(p))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Permutation[A]]("p")
				pIn := b.Assume()
				b.Show(
					"a homomorphism of abelian groups preserves the integer action",
					By(
						pIn,
						homs.At(p),
						unitGroup,
						tate_module.GroupIntegerModuleHom.At(U, U, b.TermAs[Fun[A, A]]("permutation_map(p)"))))
			}))
		action := a.Have(
			"the automorphism group acts on the units by its permutations",
			"group_action(galois_group(M, K, L), «units».carrier, permutation_map)",
			Simp(Fwd(group_action.GroupAction)),
			SplitConjAll(
				Case(
					"the automorphisms form a group",
					By(groupOn)),
				Case(
					"the linear maps keep the coefficient carrier",
					Derive(func(b *Argument) {
						p := b.FixAs[Permutation[A]]("p")
						x := b.FixAs[A]("x")
						inside := b.Assume()
						linear := b.Have(
							"p acts by a linear map",
							"module_homomorphism(int_ring, «units», «units», permutation_map(p))",
							By(inside, maps.At(p)))
						b.Show(
							"a linear map sends each unit to a unit",
							By(inside, module_homomorphism.HomIn.Read(linear).AsFact().At(x)))
					})),
				Case(
					"the identity permutation fixes every element",
					By(groupParts[1], symmetric_group.MapIdentity)),
				Case(
					"a composite acts by composition",
					By(groupParts[0], symmetric_group.MapCompose))))
		a.Show(
			"the unit group carries the resulting action on an integer module",
			By(action, maps, tate_module.GroupIntegerModuleOn.Read(unitGroup), group_module.GroupModuleDef))
	}),
})}

// Hilbert90 — The first cohomology of the automorphism group of a finite
// field extension with coefficients in its units vanishes.
var Hilbert90 = hilbert90Thm{family.Add(registry.ProofEntry{
	Name: "Hilbert90",
	Key:  "prop_9a6c4fe447c965af",
	Reading: "The extension is asked to be finite, not Galois: the statement is about " +
		"the group of automorphisms of L that fix K, whatever its fixed field. The module is " +
		"written multiplicatively, so its zero is one and a coboundary is a quotient σ(b)/b.",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subfield(M, L)",
			"K ⊆ L",
			"finite_extension(M, K, L)",
		},
		Conclusion: "group_module(int_ring, galois_group(M, K, L), «units», permutation_map) ∧ " +
			"cocycles(«cochains», 1) = coboundaries(«cochains», 1)",
		Abbrev: Abbrev{
			{Name: "unitGroup", Text: "field_units(restrict_field(M, L))"},
			{Name: "units", Text: "group_integer_module(«unitGroup»)"},
			{Name: "cochains", Text: "group_cochain_complex(int_ring, " +
				"    galois_group(M, K, L), " +
				"    «units», " +
				"    permutation_map)"},
			{Name: "empty", Text: "λj:num. galois_group(M, K, L).one"},
			{Name: "oneTuple", Text: "λp:permutation(A). family_cons(p, «empty»)"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K, L *Expr[Set[A]], given Fact) {
		h := a.Conjuncts(
			given,
			"K is a subfield",
			"L is a subfield",
			"K lies in L",
			"the extension is finite")
		ambient := a.TermAs[FieldOps[A]]("M")
		G := a.TermAs[group.GroupOps[Permutation[A]]]("galois_group(M, K, L)")
		N := a.TermAs[ModuleOps[Int, A]]("«units»")
		Z := a.TermAs[RingOps[Int]]("int_ring")
		P := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
		one := a.TermAs[Nat]("1")
		zero := a.TermAs[Nat]("0")
		groupOn := a.Have(
			"the automorphisms form a group",
			"group_on(galois_group(M, K, L))",
			By(field_automorphism.GaloisGroupOn.Read(M).At(K, L)))
		restricted := a.Have(
			"the restricted operations are a field on L",
			"field_on(restrict_field(M, L))",
			By(h[1], field.SubfieldFieldOn.Read(M).At(L)))
		unitGroup := a.Have(
			"the units of L form an abelian group",
			"abelian_group_on(«unitGroup»)",
			By(field.FieldUnitsAbelianGroupOn.Read(restricted)))
		unitOn := abelian_group.GroupOn.Read(unitGroup)
		ops := a.Have(
			"the units use the multiplicative operations of the field",
			"«unitGroup».carrier = L ∖ {M.zero} ∧ "+
				"«unitGroup».mul = M.mul ∧ "+
				"«unitGroup».one = M.one ∧ "+
				"«unitGroup».inv = M.inv",
			Simp(
				Fwd(field.FieldUnitsDef),
				Fwd(field.RestrictFieldDef),
				Fwd(field.FieldCarrierDef),
				Fwd(field.FieldZeroDef),
				Fwd(field.FieldMulDef),
				Fwd(field.FieldOneDef),
				Fwd(field.FieldInvDef)),
			Basic())
		unitOps := a.Have(
			"integer module operations are the unit group operations",
			"«units».carrier = «unitGroup».carrier ∧ "+
				"«units».zero = «unitGroup».one ∧ "+
				"«units».add = «unitGroup».mul ∧ "+
				"«units».neg = «unitGroup».inv",
			Simp(Fwd(tate_module.GroupIntegerModuleDef)),
			Basic())
		groupMul := a.Have(
			"the Galois group uses composition as its product",
			"galois_group(M, K, L).mul = (λp:permutation(A). λq:permutation(A). p * q)",
			Simp(
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(group.RestrictGroupDef),
				Fwd(symmetric_group.PermutationGroupDef)),
			Basic())
		member := a.Have(
			"the group carrier consists of automorphisms of L fixing K",
			"galois_group(M, K, L).carrier = field_automorphisms(M, K, L)",
			By(field_automorphism.GaloisGroupCarrier.At(ambient, K, L)))
		coeff := a.Have(
			"the units form a module of the Galois group",
			"group_module(int_ring, galois_group(M, K, L), «units», permutation_map)",
			By(M, h[1], At(UnitsGaloisModule, ambient, K, L)))
		mod := group_module.GroupModuleModule.Read(coeff)
		complex := a.Have(
			"the group cochains form a cochain complex",
			"cochain_complex(int_ring, «cochains»)",
			By(coeff, At(group_cohomology.GroupCochainComplex, Z, G, N, P)))
		finite := a.Have(
			"the group of a finite extension is finite",
			"finite(galois_group(M, K, L).carrier)",
			By(given, member, field_automorphism.AutomorphismsBound.Read(M).At(K, L)))
		automorphisms := a.Have(
			"the group consists of automorphisms of L fixing K",
			"galois_group(M, K, L).carrier ⊆ field_automorphisms(M, K, L)",
			BySets())
		closed := a.Have(
			"the group is closed under composition",
			Statement{
				Binders: "∀p q:permutation(A).",
				Hypotheses: []string{
					"p ∈ galois_group(M, K, L).carrier",
					"q ∈ galois_group(M, K, L).carrier",
				},
				Conclusion: "p * q ∈ galois_group(M, K, L).carrier",
			},
			By(groupMul, group.MulIn.Read(groupOn)))
		terms := a.Have(
			"the group complex terms are the functions supported on the tuples",
			"∀n:num. "+
				"    «cochains».terms(n) = "+
				"    fun_module(«units».zero, «units».carrier, group_tuples(galois_group(M, K, L), n))",
			Simp(Fwd(group_cohomology.GroupCochainComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			Basic())
		previous := a.Have(
			"the first coboundaries are the image of the zero differential",
			"coboundaries(«cochains», 1) = image(«cochains».d(0), «cochains».terms(0))",
			By(cochain_complex.CoboundariesSucc.Read(complex).At(zero), nat_arith.AddLeftZeroClause.At(one)))
		forward := a.Have(
			"every one-cocycle is a coboundary",
			"cocycles(«cochains», 1) ⊆ coboundaries(«cochains», 1)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(set_basic.SubsetDef)))
				c := b.FixAs[Fun[Fun[Nat, Permutation[A]], A]]("c")
				cycle := b.Assume()
				cycleParts := b.Conjuncts(
					b.Have(
						"a 1-cocycle is a 1-cochain and a crossed homomorphism",
						"c ∈ fun_module(«units».zero, «units».carrier, group_tuples(galois_group(M, K, L), 1)) ∧ "+
							"(∀p q:permutation(A). "+
							"    p ∈ galois_group(M, K, L).carrier ∧ q ∈ galois_group(M, K, L).carrier ⇒ "+
							"    c(«oneTuple»(galois_group(M, K, L).mul(p, q))) = "+
							"    «units».add(c(«oneTuple»(p)), permutation_map(p, c(«oneTuple»(q)))))",
						By(cycle, coeff, At(group_cohomology.GroupCocycleOneCrossed, Z, G, N, P, c))),
					"c is a 1-cochain",
					"c is a crossed homomorphism")
				cochain := b.Unfolded(cycleParts[0], function_module.FunModuleDef)
				values := b.Have(
					"the cochain takes values in the units",
					"∀t:(num → permutation(A)). c(t) ∈ «unitGroup».carrier",
					BySets(cochain))
				support := b.Have(
					"the cochain vanishes outside the one-tuples",
					"∀t:(num → permutation(A)). t ∉ group_tuples(galois_group(M, K, L),1) ⇒ c(t) = «units».zero",
					BySets(cochain))
				u, uDef := b.LetAs[Fun[Permutation[A], A]]("u", "λp:permutation(A). c(«oneTuple»(p))")
				inUnits := b.Have(
					"this map has unit values",
					"∀p:permutation(A). u(p) ∈ «unitGroup».carrier",
					By(uDef, values))
				cocycle := b.Have(
					"written multiplicatively, u is a crossed homomorphism",
					Statement{
						Binders: "∀p q:permutation(A).",
						Hypotheses: []string{
							"p ∈ galois_group(M, K, L).carrier",
							"q ∈ galois_group(M, K, L).carrier",
						},
						Conclusion: "u(p * q) = u(p) * permutation_map(p, u(q))",
					},
					Derive(func(d *Argument) {
						p, q := d.FixAs[Permutation[A]]("p"), d.FixAs[Permutation[A]]("q")
						inGroup := d.Assume()
						d.Show(
							"the crossed rule at p and q, the sum of the units being the field product",
							By(inGroup, uDef, groupMul, unitOps, ops, cycleParts[1].At(p, q)))
					}))
				valued := b.Have(
					"the cocycle takes nonzero values in L",
					"∀p:permutation(A). p ∈ galois_group(M, K, L).carrier ⇒ u(p) ∈ L ∧ u(p) ≠ M.zero",
					BySets(ops, inUnits))
				H := b.TermAs[Set[Permutation[A]]]("galois_group(M, K, L).carrier")
				_, coboundary := b.ObtainAs[A](
					"Hilbert 90 gives a multiplicative coboundary witness",
					"∃x:A. "+
						"    x ∈ L ∧ "+
						"    x ≠ M.zero ∧ "+
						"    (∀p:permutation(A). "+
						"        p ∈ galois_group(M, K, L).carrier ⇒ u(p) = permutation_map(p,x) * M.inv(x))",
					By(
						h[1],
						finite,
						automorphisms,
						closed,
						valued,
						cocycle,
						field_automorphism.Hilbert90Cocycle.Read(M).At(K, L, H, u)))
				coboundaryParts := b.Conjuncts(
					coboundary,
					"the witness is in L",
					"the witness is nonzero",
					"the cocycle is the prescribed coboundary")
				b0, b0Def := b.LetAs[Fun[Fun[Nat, Permutation[A]], A]](
					"b0", "λt:(num → permutation(A)). COND(t = «empty», x, M.one)")
				b0Value := b.Have(
					"the witness takes value x at the empty tuple",
					"b0(«empty») = x",
					Simp(Fwd(b0Def)),
					Basic())
				xIn := b.Have(
					"x lies in the coefficient module",
					"x ∈ «units».carrier",
					BySets(coboundary))
				witness := b.Have(
					"the witness defines a zero-cochain",
					"b0 ∈ «cochains».terms(0)",
					Simp(Fwd(terms), Fwd(function_module.FunModuleDef), Fwd(b0Def)),
					BySets(At(group_cohomology.GroupTuplesZero, G), xIn, group.OneIn.Read(unitOn)))
				equality := b.Have(
					"the coboundary of b0 is c",
					"«cochains».d(0,b0) = c",
					Derive(func(v *Argument) {
						v.Do(Funext())
						t := v.FixAs[Fun[Nat, Permutation[A]]]("t")
						v.Cases(v.Term("t ∈ group_tuples(galois_group(M, K, L),1)"))
						v.When(
							"evaluate on a one-tuple",
							func(k *Argument, inTuples Fact) {
								g := k.TermAs[Permutation[A]]("t(0)")
								first := k.Have(
									"the first coordinate stands before the padding",
									"0 < 1",
									ByArith())
								inGroup := k.Have(
									"the first coordinate is a group member",
									"t(0) ∈ galois_group(M, K, L).carrier",
									BySets(inTuples, first, group_cohomology.GroupTuplesDef.At(G, one)))
								canonical := k.Have(
									"the first coordinate determines the tuple",
									"t = «oneTuple»(t(0))",
									By(inTuples, At(group_cohomology.GroupTupleOneCanonical, G, t)))
								indexed := k.Have(
									"u reads c at the canonical tuple",
									"u(t(0)) = c(«oneTuple»(t(0)))",
									Simp(Fwd(uDef)),
									Basic())
								original := k.Have(
									"c takes the cocycle value at the first coordinate",
									"c(t) = u(t(0))",
									By(Normalized, canonical, indexed))
								k.Show(
									"the formula at a one-tuple is the Hilbert 90 coboundary",
									Simp(Fwd(group_cohomology.GroupCochainComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
									By(
										mod,
										xIn,
										b0Value,
										inTuples,
										unitOps,
										ops,
										original,
										inGroup,
										coboundaryParts[2].At(g),
										At(group_cohomology.GroupCoboundaryZeroAt, Z, G, N, P, b0, t)))
							})
						v.Otherwise(
							"both functions vanish outside the one-tuples",
							func(k *Argument, outside Fact) {
								off := k.Have(
									"t lies outside the target tuples",
									"t ∉ group_tuples(galois_group(M, K, L),0 + 1)",
									By(outside, nat_arith.AddLeftZeroClause.At(one)))
								diff := k.Have(
									"the differential is zero outside its support",
									"«cochains».d(0,b0,t) = «units».zero",
									By(off, At(group_cohomology.GroupCoboundaryOutside, Z, G, N, P, zero, b0, t)))
								vanishes := k.Have(
									"c vanishes outside its support",
									"c(t) = «units».zero",
									By(outside, support.At(t)))
								k.Show(
									"the cochain and the differential have the same zero value",
									By(diff, vanishes))
							})
					}))
				b.Show(
					"b0 is a preimage under the zero differential",
					Simp(Fwd(previous), Fwd(set_basic.InImage)),
					Witness(b0),
					By(witness, equality))
			}))
		a.Show(
			"the group module has zero first cohomology",
			SplitConj(
				Case(
					"the field action defines the coefficient module",
					By(coeff)),
				Case(
					"the cocycles and coboundaries have both inclusions",
					BySets(forward, cochain_complex.CoboundariesSubsetCocycles.Read(complex).At(one)))))
	}),
})}
