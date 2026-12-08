package kummer_pair

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

type _Lattice = Prod[Set[A], Set[A]]

type _KummerPair = Prod[_Lattice, A]

// InKummerPairClass — a pair lies in the class of P exactly when it is P
// scaled by a nonzero element of the field: its lattice pair by g and its
// function by the n-th power of g.
var InKummerPairClass = inKummerPairClassThm{family.Add(registry.ProofEntry{
	Name: "InKummerPairClass",
	Key:  "prop_94011b2154aadaab",
	Build: family.Theorem("∀L:field_ops(A). ∀n:num. ∀P Q:prod(prod(set(A), set(A)), A). "+
		"    Q ∈ kummer_pair_class(L, n, P) ⇔ ∃g:A. g ∈ L.carrier ∧ g ≠ L.zero ∧ Q = «scaling»(g, P)",
		func(
			a *Argument,
			L *Expr[FieldOps[A]],
			n *Expr[Nat],
			P, Q *Expr[_KummerPair],
		) {
			a.Do(Simp(Fwd(KummerPairClassDef), Fwd(equivalence.InClass), Fwd(KummerPairMultipleDef)))
			a.Iff()
			a.Forward(
				"the unit relating P to Q scales P to Q",
				func(b *Argument, multiple Fact) {
					g, scale := b.UnpackAs[A](multiple, "g")
					b.Show(
						"the scaled lattice pair and function are the two components of Q",
						Witness(g),
						BySets(scale, pairs.PairEta.At(Q)))
				})
			a.Backward(
				"a scaling of P is a multiple of P",
				func(b *Argument, scaled Fact) {
					g, scaling := b.UnpackAs[A](scaled, "g")
					I := b.TermAs[_Lattice]("lattice_pair_scale(L.mul, g, fst(P))")
					z := b.TermAs[A]("L.mul(monoid_pow(L.mul, L.one, g, n), snd(P))")
					b.Show(
						"project the scaling to its two components",
						Witness(g),
						BySets(scaling, pairs.Fst.At(I, z), pairs.Snd.At(I, z)))
				})
		}),
})}

// KummerPresentation — the Kummer pairs form an abelian group, and the
// Kummer classes are the cosets of its subgroup of principal Kummer pairs.
// A field unit acts on the two coordinates by its principal pair and its
// n-th power.
var KummerPresentation = kummerPresentationThm{family.Add(registry.ProofEntry{
	Name: "KummerPresentation",
	Key:  "prop_9c5db847a8fd13cf",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀n:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
		},
		Conclusion: "abelian_group_on(kummer_pair_group(L, A₀, A₁, A₀₁, n)) ∧ " +
			"group_homomorphism(field_units(L), «pairGroup», «principalPair») ∧ " +
			"group_homomorphism(field_units(L), kummer_pair_group(L, A₀, A₁, A₀₁, n), «diagonal») ∧ " +
			"subgroup(kummer_pair_group(L, A₀, A₁, A₀₁, n), principal_kummer_pairs(L, A₀, A₁, n)) ∧ " +
			"(∀P Q:prod(prod(set(A), set(A)), A). " +
			"    P ∈ «kummerPairs»(n) ⇒ (kummer_pair_multiple(L, n, P, Q) ⇔ Q ∈ «coset»(n, P))) ∧ " +
			"kummer_class_group(L, A₀, A₁, A₀₁, n) = " +
			"quotient_group(kummer_pair_group(L, A₀, A₁, A₀₁, n), principal_kummer_pairs(L, A₀, A₁, n))",
		Abbrev: Abbrev{
			{Name: "unitPower", Text: "λu:A. monoid_pow(L.mul, L.one, u, n)"},
			{Name: "diagonal", Text: "λu:A. («principalPair»(u), «unitPower»(u))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n *Expr[Nat],
		datum Fact,
	) {
		fieldUnits := field.FieldUnitsAbelianGroupOn.Read(L)
		pairsAbelian := a.Have(
			"the invertible lattice pairs form an abelian group",
			"abelian_group_on(«pairGroup»)",
			By(datum, invertible_lattice_pair.InvertiblePairsGroup.Read(L).At(A0, A1, A01, t)))
		principal := a.Have(
			"the principal pair map is a homomorphism from the field units to the invertible pairs",
			"group_homomorphism(field_units(L), «pairGroup», «principalPair»)",
			By(datum, invertible_lattice_pair.PrincipalPairHomomorphism.Read(L).At(A0, A1, A01, t)))
		pairPower := a.Have(
			"the n-th power map on invertible pairs is a homomorphism",
			"group_homomorphism(«pairGroup», «pairGroup», λM:prod(set(A), set(A)). «pairPower»(M, n))",
			By(group_homomorphism.PowerHomomorphism.Read(pairsAbelian).At(n)))
		unitPower := a.Have(
			"the n-th power map on the field units is a homomorphism",
			"group_homomorphism(field_units(L), field_units(L), «unitPower»)",
			By(group_homomorphism.PowerHomomorphism.Read(fieldUnits).At(n), field.FieldUnitsDef))
		fiberProduct := a.Have(
			"the Kummer pairs are the fiber product of the n-th power and the principal pair map",
			"«kummerPairs»(n) = «fiberProduct»",
			BySets(KummerPairDef.AsFact().At(a.TermAs[FieldOps[A]]("L"), A0, A1, A01, n)))
		invertibles := a.TermAs[group.GroupOps[_Lattice]]("«pairGroup»")
		units := a.TermAs[group.GroupOps[A]]("field_units(L)")
		power := a.TermAs[Fun[_Lattice, _Lattice]]("λM:prod(set(A), set(A)). «pairPower»(M, n)")
		principalMap := a.TermAs[Fun[A, _Lattice]]("«principalPair»")
		kummerPairGroup := a.Have(
			"the fiber product of two homomorphisms from abelian groups is an abelian group",
			"abelian_group_on(kummer_pair_group(L, A₀, A₁, A₀₁, n))",
			Unfold(KummerPairGroupDef),
			By(
				pairsAbelian,
				fieldUnits,
				principal,
				pairPower,
				fiberProduct,
				group_homomorphism.FiberProductAbelianGroupOn.At(
					invertibles, units, invertibles, power, principalMap),
				field.FieldUnitsDef))
		diagonal := a.Have(
			"a unit u gives the Kummer pair of its principal pair and its n-th power",
			"group_homomorphism(field_units(L), kummer_pair_group(L, A₀, A₁, A₀₁, n), «diagonal»)",
			group_homomorphism.GroupHomomorphism.Intro(
				Case(
					"the field units form the source group",
					By(abelian_group.GroupOn.Read(fieldUnits))),
				Case(
					"the Kummer pairs form the target group",
					By(abelian_group.GroupOn.Read(kummerPairGroup))),
				Case(
					"the principal pair of u to the n-th power is the principal pair of the n-th power of u",
					Unfold(KummerPairGroupDef),
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						member := b.Assume()
						b.Show(
							"the two coordinates lie in the fiber product because the principal map preserves powers",
							fiberProduct.Rw(),
							BySets(
								member,
								group_homomorphism.MapIn.Read(unitPower).AsFact().At(x),
								group_homomorphism.MapIn.Read(principal).AsFact().At(x),
								group_homomorphism.MapPow.Read(principal).AsFact().At(x, n),
								pairs.Fst,
								pairs.Snd,
								field.FieldUnitsDef))
					})),
				Case(
					"each coordinate preserves products",
					Unfold(KummerPairGroupDef),
					Derive(func(b *Argument) {
						x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
						members := b.Assume()
						b.Show(
							"the principal map and the power map both preserve the product of x and y",
							By(
								members,
								group_homomorphism.MapMul.Read(unitPower).AsFact().At(x, y),
								group_homomorphism.MapMul.Read(principal).AsFact().At(x, y),
								pairs.Fst,
								pairs.Snd))
					}))))
		subgroup := a.Have(
			"the principal Kummer pairs, the image of the diagonal map, form a subgroup",
			"subgroup(kummer_pair_group(L, A₀, A₁, A₀₁, n), principal_kummer_pairs(L, A₀, A₁, n))",
			Unfold(PrincipalKummerPairsDef),
			By(group_homomorphism.ImageSubgroup.Read(diagonal)))
		scalarProduct := a.Have(
			"multiplying a Kummer pair by the diagonal pair of "+
				"u scales the pair by u and its trivialization by uⁿ",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A). ∀u:A.",
				Hypotheses: []string{"P ∈ «kummerPairs»(n)", "u ∈ L.carrier ∖ {L.zero}"},
				Conclusion: "«product»(P, «diagonal»(u)) = «scaling»(u, P)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[_KummerPair]("P")
				u := b.FixAs[A]("u")
				given := b.Assume()
				b.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
				coordinates := b.Have(
					"P consists of an invertible lattice pair and a nonzero function, and u belongs to L",
					"u ∈ L.carrier ∧ «invertible»(fst(P)) ∧ snd(P) ∈ L.carrier ∖ {L.zero}",
					BySets(given, KummerPairDef.At(b.TermAs[FieldOps[A]]("L"), A0, A1, A01, n, P)))
				lattice := b.TermAs[_Lattice]("fst(P)")
				b.Show(
					"commute the scalar past each coordinate and use the action of its principal pair",
					By(
						given,
						coordinates,
						datum,
						invertible_lattice_pair.InvertibleLatticePairDef.At(
							b.TermAs[module_record.RingOps[A]]("field_ring(L)"),
							A0,
							A1,
							A01,
							lattice),
						invertible_lattice_pair.PrincipalPairMul.Read(L).AsFact().At(A0, A1, A01, t, u, lattice),
						group_homomorphism.MapIn.Read(unitPower).AsFact().At(u),
						group_homomorphism.MapIn.Read(principal).AsFact().At(u),
						abelian_group.CommOn.Read(fieldUnits).AsFact().At(
							b.TermAs[A]("snd(P)"), b.TermAs[A]("«unitPower»(u)")),
						abelian_group.CommOn.Read(pairsAbelian).AsFact().At(
							lattice, b.TermAs[_Lattice]("«principalPair»(u)"))))
			}))
		orbit := a.Have(
			"the coset of a Kummer pair consists of its scalings by the units",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ «kummerPairs»(n)"},
				Conclusion: "«coset»(n, P) = image(λu:A. «scaling»(u, P), L.carrier ∖ {L.zero})",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[_KummerPair]("P")
				member := b.Assume()
				b.Show(
					"the image of the diagonal map followed by multiplication by P is the image under scaling",
					Unfold(PrincipalKummerPairsDef),
					Simp(Fwd(group.LeftCosetDef), Rev(set_image.ImageCompose), Fwd(functions.ComposeApply)),
					By(
						member,
						scalarProduct.At(P),
						set_image.ImageCongruence.At(
							b.TermAs[Fun[A, _KummerPair]]("λu:A. «product»(P, «diagonal»(u))"),
							b.TermAs[Fun[A, _KummerPair]]("λu:A. «scaling»(u, P)"),
							b.TermAs[Set[A]]("L.carrier ∖ {L.zero}"))))
			}))
		multiple := a.Have(
			"being a multiple of a Kummer pair is membership in its coset",
			Statement{
				Binders:    "∀P Q:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ «kummerPairs»(n)"},
				Conclusion: "kummer_pair_multiple(L, n, P, Q) ⇔ Q ∈ «coset»(n, P)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[_KummerPair]("P")
				Q := b.FixAs[_KummerPair]("Q")
				member := b.Assume()
				b.Do(GroupPremises(member, orbit.At(P)).Rw(), Simp(Fwd(set_basic.InImage)))
				fieldOps := b.TermAs[FieldOps[A]]("L")
				b.Show(
					"the multiples of P form its class, whose members are its scalings by the units",
					BySets(
						InKummerPairClass.At(fieldOps, n, P, Q),
						KummerPairClassDef.At(fieldOps, n, P),
						equivalence.InClass.At(
							b.TermAs[Fun2[_KummerPair, _KummerPair, Bool]]("kummer_pair_multiple(L, n)"), P, Q)))
			}))
		principals := a.TermAs[Set[_KummerPair]]("principal_kummer_pairs(L, A₀, A₁, n)")
		relation := a.TermAs[Fun2[_KummerPair, _KummerPair, Bool]]("kummer_pair_multiple(L, n)")
		opened, openedSubgroup :=
			a.Unfolded(kummerPairGroup, KummerPairGroupDef), a.Unfolded(subgroup, KummerPairGroupDef)
		classes := a.Have(
			"the Kummer classes are the cosets, and the principal Kummer pairs are the class of the identity",
			"quotient_on(«kummerPairs»(n), kummer_pair_multiple(L, n)) = "+
				"left_cosets(«product», «kummerPairs»(n), principal_kummer_pairs(L, A₀, A₁, n)) ∧ "+
				"equivalence_class(kummer_pair_multiple(L, n), ((A₀, A₁), L.one)) = "+
				"principal_kummer_pairs(L, A₀, A₁, n)",
			By(
				openedSubgroup,
				multiple,
				quotient_group.CosetRelationQuotient.Read(abelian_group.GroupOn.Read(opened)).At(
					principals, relation)))
		sameGroup := a.Have(
			"the setwise product and inverse of Kummer classes are the operations of the quotient group",
			"kummer_class_group(L, A₀, A₁, A₀₁, n) = "+
				"quotient_group(kummer_pair_group(L, A₀, A₁, A₀₁, n), principal_kummer_pairs(L, A₀, A₁, n))",
			Simp(
				Fwd(KummerClassGroupDef),
				Fwd(KummerPairClassDef),
				Fwd(KummerPairGroupDef),
				Fwd(quotient_group.QuotientGroupDef),
				Fwd(quotient_group.SetMulDef),
				Fwd(quotient_group.SetInvDef),
				Fwd(set_image.SimpleImage)),
			By(classes))
		a.Show(
			"the principal Kummer pairs act by changing trivializations, "+
				"and their cosets are exactly the Kummer classes",
			By(kummerPairGroup, principal, diagonal, subgroup, multiple, sameGroup))
	}),
})}

// KummerClassGroup — the classes of level n Kummer pairs form an abelian group.
var KummerClassGroup = kummerClassGroupThm{family.Add(registry.ProofEntry{
	Name: "KummerClassGroup",
	Key:  "prop_d98e9ea7a3b2a794",
	Reading: "At level zero a Kummer pair consists of an invertible pair and a common " +
		"unit of the charts, and scaling by g multiplies the unit by g⁰ = 1: the classes " +
		"of level zero are the product of the classes of pairs with the common units.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀n:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
		},
		Conclusion: "abelian_group_on(kummer_class_group(L, A₀, A₁, A₀₁, n))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			n *Expr[Nat],
			datum Fact,
		) {
			parts := a.Conjuncts(
				GroupPremises(datum, KummerPresentation.Read(L).At(A0, A1, A01, t, n)),
				"the Kummer pairs form an abelian group",
				"the principal pair map is a homomorphism",
				"the diagonal map is a homomorphism",
				"the principal Kummer pairs form a subgroup",
				"the multiples of a Kummer pair form its coset",
				"the class group is the quotient by the principal Kummer pairs")
			a.Show(
				"a quotient of an abelian group by a subgroup is abelian",
				parts[5].Rw(),
				By(parts[3], quotient_group.QuotientAbelianGroupOn.Read(parts[0])))
		}),
})}

// KummerClassProjection — taking the class of a Kummer pair is a
// homomorphism from the group of Kummer pairs onto the group of Kummer
// classes, and the class of a Kummer pair is its coset of the principal
// Kummer pairs.
var KummerClassProjection = kummerClassProjectionThm{family.Add(registry.ProofEntry{
	Name: "KummerClassProjection",
	Key:  "prop_6ed96da287248152",
	Reading: "This is the quotient map of KummerPresentation read as the class map: the Kummer " +
		"classes are the cosets of the principal Kummer pairs, so every class is the class of a " +
		"Kummer pair and the product of the classes of two Kummer pairs is the class of their product.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀n:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
		},
		Conclusion: "group_homomorphism(kummer_pair_group(L, A₀, A₁, A₀₁, n), " +
			"    kummer_class_group(L, A₀, A₁, A₀₁, n), " +
			"    kummer_pair_class(L, n)) ∧ " +
			"image(kummer_pair_class(L, n), «kummerPairs»(n)) = " +
			"kummer_class_group(L, A₀, A₁, A₀₁, n).carrier ∧ " +
			"(∀P:prod(prod(set(A), set(A)), A). " +
			"    P ∈ «kummerPairs»(n) ⇒ kummer_pair_class(L, n, P) = «coset»(n, P))",
		Abbrev: Abbrev{
			{Name: "toClass", Text: "λj:num. " +
				"    coset_map(kummer_pair_group(L, A₀, A₁, A₀₁, j).mul, principal_kummer_pairs(L, A₀, A₁, j))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n *Expr[Nat],
		datum Fact,
	) {
		parts := a.Conjuncts(
			GroupPremises(datum, KummerPresentation.Read(L).At(A0, A1, A01, t, n)),
			"the Kummer pairs form an abelian group",
			"the principal pair map is a homomorphism",
			"the diagonal map is a homomorphism",
			"the principal Kummer pairs form a subgroup",
			"the multiples of a Kummer pair form its coset",
			"the class group is the quotient by the principal Kummer pairs")
		principals := a.TermAs[Set[_KummerPair]]("principal_kummer_pairs(L, A₀, A₁, n)")
		normal := a.Have(
			"the principal Kummer pairs form a normal subgroup",
			"normal_subgroup(kummer_pair_group(L, A₀, A₁, A₀₁, n), principal_kummer_pairs(L, A₀, A₁, n))",
			By(parts[3], abelian_group.SubgroupNormal.Read(parts[0]).At(principals)))
		quotient := a.Have(
			"the coset map is a homomorphism onto the class group",
			"group_homomorphism(kummer_pair_group(L, A₀, A₁, A₀₁, n), "+
				"    kummer_class_group(L, A₀, A₁, A₀₁, n), "+
				"    «toClass»(n)) ∧ "+
				"image(«toClass»(n), kummer_pair_group(L, A₀, A₁, A₀₁, n).carrier) = "+
				"kummer_class_group(L, A₀, A₁, A₀₁, n).carrier",
			parts[5].Rw(),
			By(
				normal,
				quotient_group.QuotientProjectionOn.Read(abelian_group.GroupOn.Read(parts[0])).At(principals)))
		carrier := a.Have(
			"the group of Kummer pairs has the Kummer pairs as its carrier",
			"kummer_pair_group(L, A₀, A₁, A₀₁, n).carrier = «kummerPairs»(n)",
			Unfold(KummerPairGroupDef))
		cosets := a.Have(
			"the class of a Kummer pair is its coset",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ «kummerPairs»(n)"},
				Conclusion: "kummer_pair_class(L, n, P) = «coset»(n, P)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[_KummerPair]("P")
				member := b.Assume()
				relation := b.Have(
					"a multiple of P is precisely a member of its coset",
					"∀Q:prod(prod(set(A), set(A)), A). kummer_pair_multiple(L, n, P, Q) ⇔ Q ∈ «coset»(n, P)",
					By(member, parts[4].At(P)))
				b.Show(
					"the class and the coset have the same elements",
					Simp(Fwd(set_basic.Extension), Fwd(KummerPairClassDef), Fwd(equivalence.EquivalenceClassDef)),
					BySets(relation))
			}))
		agrees := a.Have(
			"the class map agrees with the coset map on the Kummer pairs",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ kummer_pair_group(L, A₀, A₁, A₀₁, n).carrier"},
				Conclusion: "kummer_pair_class(L, n, P) = «toClass»(n, P)",
			},
			Unfold(KummerPairGroupDef),
			Simp(Fwd(group.CosetMapDef)),
			By(cosets))
		classMap := a.Have(
			"the class map has the homomorphism laws and the image of the coset map",
			"group_homomorphism(kummer_pair_group(L, A₀, A₁, A₀₁, n), "+
				"    kummer_class_group(L, A₀, A₁, A₀₁, n), "+
				"    kummer_pair_class(L, n)) ∧ "+
				"image(kummer_pair_class(L, n), kummer_pair_group(L, A₀, A₁, A₀₁, n).carrier) = "+
				"image(«toClass»(n), kummer_pair_group(L, A₀, A₁, A₀₁, n).carrier)",
			By(
				quotient,
				agrees,
				group_homomorphism.AgreeingMapHomomorphism.At(
					a.TermAs[group.GroupOps[_KummerPair]]("kummer_pair_group(L, A₀, A₁, A₀₁, n)"),
					a.TermAs[group.GroupOps[Set[_KummerPair]]]("kummer_class_group(L, A₀, A₁, A₀₁, n)"),
					a.TermAs[Fun[_KummerPair, Set[_KummerPair]]]("«toClass»(n)"),
					a.TermAs[Fun[_KummerPair, Set[_KummerPair]]]("kummer_pair_class(L, n)"))))
		a.Show(
			"every class is the class of a Kummer pair, and that class is its coset",
			By(a.Simplified(classMap, Fwd(carrier)), a.Simplified(quotient, Fwd(carrier)), cosets))
	}),
})}

// KummerClassOfMember — a pair lies in the class of a Kummer pair P exactly
// when it is a Kummer pair whose class is the class of P: the class of a
// Kummer pair holds only Kummer pairs, and is the class of each of them.
var KummerClassOfMember = kummerClassOfMemberThm{family.Add(registry.ProofEntry{
	Name: "KummerClassOfMember",
	Key:  "prop_f8d905e481fe4bfb",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀n:num. ∀P Q:prod(prod(set(A), set(A)), A).",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
			"kummer_pair(L, A₀, A₁, A₀₁, n, P)",
		},
		Conclusion: "Q ∈ kummer_pair_class(L, n, P) ⇔ " +
			"kummer_pair(L, A₀, A₁, A₀₁, n, Q) ∧ kummer_pair_class(L, n, Q) = kummer_pair_class(L, n, P)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			datum Fact,
			n *Expr[Nat],
			P *Expr[_KummerPair],
			member Fact,
			Q *Expr[_KummerPair],
		) {
			presentation := a.Conjuncts(
				GroupPremises(datum, KummerPresentation.Read(L).At(A0, A1, A01, t, n)),
				"the Kummer pairs form an abelian group",
				"the principal pair map is a homomorphism",
				"the diagonal map is a homomorphism",
				"the principal Kummer pairs form a subgroup",
				"the multiples of a Kummer pair form its coset",
				"the class group is the quotient by the principal Kummer pairs")
			classes := a.Conjuncts(
				GroupPremises(datum, KummerClassProjection.Read(L).At(A0, A1, A01, t, n)),
				"taking the Kummer class is a homomorphism",
				"each Kummer class is the class of a Kummer pair",
				"the class of a Kummer pair is its coset")
			opened := abelian_group.GroupOn.Read(a.Unfolded(presentation[0], KummerPairGroupDef))
			subgroup := a.Unfolded(presentation[3], KummerPairGroupDef)
			principals := a.TermAs[Set[_KummerPair]]("principal_kummer_pairs(L, A₀, A₁, n)")
			principalsIn := a.Have(
				"the principal Kummer pairs are Kummer pairs",
				"principal_kummer_pairs(L, A₀, A₁, n) ⊆ «kummerPairs»(n)",
				By(group.SubgroupSubset.Read(subgroup)))
			a.Iff()
			a.Forward(
				"a member of the class of P lies in its coset, which is a coset of each of its members",
				func(b *Argument, inClass Fact) {
					inCoset := b.Have(
						"Q belongs to the coset of P",
						"Q ∈ «coset»(n, P)",
						By(member, inClass, classes[2].At(P)))
					qIn := b.Have(
						"Q is itself a Kummer pair",
						"Q ∈ «kummerPairs»(n)",
						By(
							member,
							inCoset,
							principalsIn,
							group.LeftCosetIn.Read(opened).AsFact().At(P, principals),
							set_basic.SubsetDef))
					equal := b.Have(
						"P and Q have the same coset",
						"«coset»(n, P) = «coset»(n, Q)",
						By(
							member,
							inCoset,
							qIn,
							principalsIn,
							subgroup,
							group.InLeftCosetOn.Read(opened).AsFact().At(P, Q, principals),
							group.LeftCosetEqOn.Read(opened).AsFact().At(P, Q, principals)))
					b.Show(
						"the cosets are the Kummer classes",
						By(qIn, member, equal, classes[2].At(P), classes[2].At(Q)))
				})
			a.Backward(
				"a Kummer pair lies in its own class",
				func(b *Argument, same Fact) {
					own := b.Have(
						"a Kummer pair Q lies in its own coset",
						"Q ∈ «coset»(n, Q)",
						By(same, subgroup, group.InOwnLeftCosetOn.Read(opened).AsFact().At(Q, principals)))
					b.Show(
						"the coset of Q is its class, the class of P",
						By(same, own, classes[2].At(Q)))
				})
		}),
})}

// KummerClassFirstComponents — forgetting the trivialization of every
// member of the class of (I, f) gives exactly the scalar multiples of I:
// the first components of a Kummer class form the class of its lattice pair.
var KummerClassFirstComponents = kummerClassFirstComponentsThm{family.Add(registry.ProofEntry{
	Name: "KummerClassFirstComponents",
	Key:  "prop_609a603c4eb7f931",
	Build: family.Theorem("∀L:field_ops(A). ∀n:num. ∀P:prod(prod(set(A), set(A)), A). "+
		"    image(fst, kummer_pair_class(L, n, P)) = curve_pair_class(field_ring(L), fst(P))",
		func(
			a *Argument,
			L *Expr[FieldOps[A]],
			n *Expr[Nat],
			P *Expr[_KummerPair],
		) {
			a.Do(Simp(Fwd(set_basic.Extension)))
			a.FixAs[_Lattice]("I")
			a.Do(Simp(
				Fwd(curve_degree.InPairClass),
				Fwd(KummerPairClassDef),
				Fwd(KummerPairMultipleDef),
				Fwd(set_basic.InImage),
				Fwd(equivalence.EquivalenceClassDef)))
			a.Iff()
			a.Forward(
				"a multiple of P has as lattice pair the multiple of the lattice pair of P",
				func(b *Argument, inImage Fact) {
					_, projected := b.UnpackAs[_KummerPair](inImage, "Q")
					parts := b.Conjuncts(
						projected,
						"I is the first component of Q",
						"Q is in the class of P")
					u, scaled := b.UnpackAs[A](parts[1], "u")
					b.Show(
						"u scales the lattice pair of P to I",
						Witness(u),
						By(Normalized, parts[0], scaled))
				})
			a.Backward(
				"a multiple of the lattice pair of P lifts by scaling the function of P",
				func(b *Argument, inClass Fact) {
					_, scaled := b.UnpackAs[A](inClass, "u")
					b.Show(
						"the lifted pair belongs to the class of P",
						Witness(b.TermAs[_KummerPair]("(I, L.mul(monoid_pow(L.mul, L.one, u, n), snd(P)))")),
						BySets(scaled, pairs.Fst, pairs.Snd))
				})
		}),
})}
