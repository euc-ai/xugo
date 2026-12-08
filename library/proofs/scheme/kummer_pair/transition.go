package kummer_pair

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// KummerTransition — raising the lattice pair to its l-th power descends
// from level l·n to level n, and it raises the underlying class to that power.
var KummerTransition = kummerTransitionThm{family.Add(registry.ProofEntry{
	Name: "KummerTransition",
	Key:  "prop_8b5af6e76bc36a38",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀n l:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
		},
		Conclusion: "group_homomorphism(«kummer»(l * n), «kummer»(n), «transition») ∧ " +
			"(∀X:set(prod(prod(set(A), set(A)), A)). " +
			"    X ∈ «kummer»(l * n).carrier ⇒ " +
			"    image(fst, «transition»(X)) = monoid_pow(«pic».mul, «pic».one, image(fst, X), l))",
		Abbrev: Abbrev{
			{Name: "transition", Text: "kummer_transition(L, A₀, A₁, n, l)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n, l *Expr[Nat],
		datum Fact,
	) {
		fieldOps := a.TermAs[FieldOps[A]]("L")
		level := a.TermAs[Nat]("l * n")
		sourcePairs := a.TermAs[group.GroupOps[_KummerPair]]("kummer_pair_group(L, A₀, A₁, A₀₁, l * n)")
		sourcePrincipals, targetPrincipals :=
			a.TermAs[Set[_KummerPair]]("principal_kummer_pairs(L, A₀, A₁, l * n)"),
			a.TermAs[Set[_KummerPair]]("principal_kummer_pairs(L, A₀, A₁, n)")
		source, target :=
			a.TermAs[group.GroupOps[Set[_KummerPair]]]("«kummer»(l * n)"),
			a.TermAs[group.GroupOps[Set[_KummerPair]]]("«kummer»(n)")
		sourceClass, targetClass :=
			a.TermAs[Fun[_KummerPair, Set[_KummerPair]]]("kummer_pair_class(L, l * n)"),
			a.TermAs[Fun[_KummerPair, Set[_KummerPair]]]("kummer_pair_class(L, n)")
		transition := a.TermAs[Fun[Set[_KummerPair], Set[_KummerPair]]]("«transition»")
		sourceData := a.Conjuncts(
			GroupPremises(datum, KummerPresentation.Read(L).At(A0, A1, A01, t, level)),
			"the Kummer pairs of level l·n form an abelian group",
			"the principal pair map is a homomorphism",
			"the diagonal map of level l·n is a homomorphism",
			"the principal Kummer pairs of level l·n form a subgroup",
			"the multiples of a Kummer pair of level l·n form its coset",
			"the classes of level l·n are the quotient by the principal Kummer pairs")
		targetData := a.Conjuncts(
			GroupPremises(datum, KummerPresentation.Read(L).At(A0, A1, A01, t, n)),
			"the Kummer pairs of level n form an abelian group",
			"the principal pair map is a homomorphism",
			"the diagonal map of level n is a homomorphism",
			"the principal Kummer pairs of level n form a subgroup",
			"the multiples of a Kummer pair of level n form its coset",
			"the classes of level n are the quotient by the principal Kummer pairs")
		sourceClasses := a.Conjuncts(
			GroupPremises(datum, KummerClassProjection.Read(L).At(A0, A1, A01, t, level)),
			"taking the class of level l·n is a homomorphism",
			"every class of level l·n is the class of a Kummer pair",
			"the class of a Kummer pair of level l·n is its coset")
		targetClasses := a.Conjuncts(
			GroupPremises(datum, KummerClassProjection.Read(L).At(A0, A1, A01, t, n)),
			"taking the class of level n is a homomorphism",
			"every class of level n is the class of a Kummer pair",
			"the class of a Kummer pair of level n is its coset")
		sourceGroup, targetGroup :=
			a.Unfolded(sourceData[0], KummerPairGroupDef), a.Unfolded(targetData[0], KummerPairGroupDef)
		sourceSubgroup, targetSubgroup :=
			a.Unfolded(sourceData[3], KummerPairGroupDef), a.Unfolded(targetData[3], KummerPairGroupDef)
		pairsAbelian := a.Have(
			"the invertible pairs form an abelian group",
			"abelian_group_on(«pairGroup»)",
			By(datum, invertible_lattice_pair.InvertiblePairsGroup.Read(L).At(A0, A1, A01, t)))
		pairsGroup := abelian_group.GroupOn.Read(pairsAbelian)
		pairPower := a.Have(
			"the l-th power map on invertible pairs is a homomorphism",
			"group_homomorphism(«pairGroup», «pairGroup», λI:prod(set(A), set(A)). «pairPower»(I, l))",
			By(group_homomorphism.PowerHomomorphism.Read(pairsAbelian).At(l)))
		mapsInto := a.Have(
			"the function that trivializes the (l·n)-th power of I trivializes the n-th power of Iˡ",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"kummer_pair(L, A₀, A₁, A₀₁, l * n, P)"},
				Conclusion: "kummer_pair(L, A₀, A₁, A₀₁, n, «powerPair»(l, P))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[_KummerPair]("P")
				given := b.Assume()
				lattice := b.TermAs[_Lattice]("fst(P)")
				b.Show(
					"the n-th power of the l-th power is the (l·n)-th power",
					Simp(Fwd(KummerPairDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					BySets(
						given,
						group.PowIn.Read(pairsGroup).AsFact().At(lattice, l),
						group.PowPow.Read(pairsGroup).AsFact().At(lattice, l, n),
						KummerPairDef.At(fieldOps, A0, A1, A01, level, P)))
			}))
		mapsProduct := a.Have(
			"the l-th power is multiplicative on the lattice pairs of Kummer pairs",
			Statement{
				Binders: "∀P Q:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{
					"kummer_pair(L, A₀, A₁, A₀₁, l * n, P)",
					"kummer_pair(L, A₀, A₁, A₀₁, l * n, Q)",
				},
				Conclusion: "«pairPower»(«pairMul»(fst(P), fst(Q)), l) = " +
					"«pairMul»(«pairPower»(fst(P), l), «pairPower»(fst(Q), l))",
			},
			Derive(func(b *Argument) {
				P, Q := b.FixAs[_KummerPair]("P"), b.FixAs[_KummerPair]("Q")
				given := b.Assume()
				left, right := b.TermAs[_Lattice]("fst(P)"), b.TermAs[_Lattice]("fst(Q)")
				invertible := b.Have(
					"both lattice pairs are invertible",
					"fst(P) ∈ «pairGroup».carrier ∧ fst(Q) ∈ «pairGroup».carrier",
					BySets(
						given,
						KummerPairDef.At(fieldOps, A0, A1, A01, level, P),
						KummerPairDef.At(fieldOps, A0, A1, A01, level, Q)))
				b.Show(
					"the l-th power map is a homomorphism",
					By(invertible, group_homomorphism.MapMul.Read(pairPower).AsFact().At(left, right)))
			}))
		powerMap := a.Have(
			"raising the lattice pair to the l-th power and "+
				"keeping the function is a homomorphism of Kummer pairs",
			"group_homomorphism(kummer_pair_group(L, A₀, A₁, A₀₁, l * n), "+
				"    kummer_pair_group(L, A₀, A₁, A₀₁, n), "+
				"    «powerPair»(l))",
			Unfold(KummerPairGroupDef),
			group_homomorphism.GroupHomomorphism.Intro(
				Case(
					"the Kummer pairs of level l·n form a group",
					By(abelian_group.GroupOn.Read(sourceGroup))),
				Case(
					"the Kummer pairs of level n form a group",
					By(abelian_group.GroupOn.Read(targetGroup))),
				Case(
					"a Kummer pair of level l·n goes to a Kummer pair of level n",
					BySets(mapsInto)),
				Case(
					"products go to products",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					BySets(mapsProduct))))
		principal := targetData[1]
		fieldUnits := abelian_group.GroupOn.Read(field.FieldUnitsAbelianGroupOn.Read(L))
		unitPowers := a.Have(
			"a unit u of level l·n becomes uˡ at level n",
			Statement{
				Binders:    "∀u:A.",
				Hypotheses: []string{"u ∈ L.carrier ∖ {L.zero}"},
				Conclusion: "monoid_pow(L.mul, L.one, u, l) ∈ L.carrier ∖ {L.zero} ∧ " +
					"«pairPower»(«principalPair»(u), l) = «principalPair»(monoid_pow(L.mul, L.one, u, l)) ∧ " +
					"monoid_pow(L.mul, L.one, u, l * n) = monoid_pow(L.mul, L.one, monoid_pow(L.mul, L.one, u, l), n)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				member := b.Assume()
				b.Do(SplitConjAll(
					Case(
						"a power of a unit is a unit",
						By(member, field.FieldUnitsDef, group.PowIn.Read(fieldUnits).AsFact().At(u, l))),
					Case(
						"the principal pair map carries powers to powers",
						By(member, field.FieldUnitsDef, group_homomorphism.MapPow.Read(principal).AsFact().At(u, l))),
					Case(
						"the exponents multiply",
						By(member, field.FieldUnitsDef, group.PowPow.Read(fieldUnits).AsFact().At(u, l, n)))))
			}))
		principalsMap := a.Have(
			"the l-th power map sends principal Kummer pairs of level l·n to principal Kummer pairs of level n",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ principal_kummer_pairs(L, A₀, A₁, l * n)"},
				Conclusion: "«powerPair»(l, P) ∈ principal_kummer_pairs(L, A₀, A₁, n)",
			},
			Unfold(PrincipalKummerPairsDef),
			Derive(func(b *Argument) {
				b.FixAs[_KummerPair]("P")
				member := b.Assume()
				u, diagonal := b.ObtainAs[A](
					"P is the diagonal pair of a unit u",
					"∃u:A. P = («principalPair»(u), monoid_pow(L.mul, L.one, u, l * n)) ∧ u ∈ L.carrier ∖ {L.zero}",
					By(member, set_basic.InImage))
				b.Show(
					"its image is the diagonal pair of uˡ",
					Simp(Fwd(set_basic.InImage)),
					Witness(b.TermAs[A]("monoid_pow(L.mul, L.one, u, l)")),
					By(diagonal, unitPowers.At(u), pairs.Fst, pairs.Snd))
			}))
		sameCoset := a.Have(
			"the Kummer pairs of one coset of level l·n go to one coset of level n",
			Statement{
				Binders:    "∀P Y:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ «kummerPairs»(l * n)", "Y ∈ «coset»(l * n, P)"},
				Conclusion: "Y ∈ «kummerPairs»(l * n) ∧ " +
					"«coset»(n, «powerPair»(l, Y)) = «coset»(n, «powerPair»(l, P))",
			},
			Derive(func(b *Argument) {
				P, Y := b.FixAs[_KummerPair]("P"), b.FixAs[_KummerPair]("Y")
				given := b.Assume()
				b.Do(SplitConj(
					Case(
						"the coset of P lies among the Kummer pairs",
						BySets(
							given,
							group.SubgroupSubset.Read(sourceSubgroup),
							group.LeftCosetIn.Read(abelian_group.GroupOn.Read(sourceGroup)).AsFact().At(P, sourcePrincipals))),
					Case(
						"the l-th power map carries principal Kummer pairs to principal Kummer pairs, so it keeps cosets",
						By(
							given,
							sourceSubgroup,
							targetSubgroup,
							principalsMap,
							quotient_group.ImageCosetWellDefined.Read(b.Unfolded(powerMap, KummerPairGroupDef)).AsFact().At(
								sourcePrincipals,
								targetPrincipals,
								P,
								Y)))))
			}))
		onCoset := a.Have(
			"the transition sends the coset of P to the coset of its powered pair",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ «kummerPairs»(l * n)"},
				Conclusion: "«transition»(«coset»(l * n, P)) = «coset»(n, «powerPair»(l, P))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[_KummerPair]("P")
				member := b.Assume()
				b.Do(Simp(Fwd(set_basic.Extension)))
				Q := b.FixAs[_KummerPair]("Q")
				b.Do(Simp(Fwd(KummerTransitionDef)))
				b.Iff()
				b.Forward(
					"a multiple of the powered pair of a member of the "+
						"coset lies in the coset of the powered pair of P",
					func(c *Argument, inImage Fact) {
						Y, atY := c.UnpackAs[_KummerPair](inImage, "Y")
						same := c.Have(
							"Y is a Kummer pair whose powered pair has the coset of the powered pair of P",
							"Y ∈ «kummerPairs»(l * n) ∧ «coset»(n, «powerPair»(l, Y)) = «coset»(n, «powerPair»(l, P))",
							By(member, atY, sameCoset.At(P, Y)))
						powered := c.Have(
							"the powered pair of Y is a Kummer pair of level n",
							"«powerPair»(l, Y) ∈ «kummerPairs»(n)",
							BySets(same, mapsInto.At(Y)))
						c.Show(
							"a multiple is a member of the coset",
							By(atY, same, powered, targetData[4].At(c.TermAs[_KummerPair]("«powerPair»(l, Y)"), Q)))
					})
				b.Backward(
					"P itself has every member of the coset of its powered pair as a multiple",
					func(c *Argument, inCoset Fact) {
						self := c.Have(
							"P belongs to its own coset",
							"P ∈ «coset»(l * n, P)",
							By(
								member,
								sourceSubgroup,
								group.InOwnLeftCosetOn.Read(abelian_group.GroupOn.Read(sourceGroup)).AsFact().At(
									P,
									sourcePrincipals)))
						powered := c.Have(
							"the powered pair of P is a Kummer pair of level n",
							"«powerPair»(l, P) ∈ «kummerPairs»(n)",
							BySets(member, mapsInto.At(P)))
						multiple := c.Have(
							"Q is a multiple of the powered pair of P",
							"kummer_pair_multiple(L, n, «powerPair»(l, P), Q)",
							By(inCoset, powered, targetData[4].At(c.TermAs[_KummerPair]("«powerPair»(l, P)"), Q)))
						c.Show(
							"P lies in its coset",
							BySets(self, multiple))
					})
			}))
		composite := a.TermAs[Fun[_KummerPair, Set[_KummerPair]]](
			"kummer_pair_class(L, n) ∘ «powerPair»(l)")
		composeHom := a.Have(
			"the l-th power followed by the class of level n is a homomorphism",
			"group_homomorphism(kummer_pair_group(L, A₀, A₁, A₀₁, l * n), "+
				"    «kummer»(n), "+
				"    kummer_pair_class(L, n) ∘ «powerPair»(l))",
			By(targetClasses[0], group_homomorphism.ComposeHom.Read(powerMap).At(target, targetClass)))
		onto := a.Have(
			"every class of level l·n is the class of an element of the group of Kummer pairs",
			"image(kummer_pair_class(L, l * n), kummer_pair_group(L, A₀, A₁, A₀₁, l * n).carrier) = "+
				"«kummer»(l * n).carrier",
			Unfold(KummerPairGroupDef))
		square := a.Have(
			"the transition of the class of P is the class of its powered pair",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ kummer_pair_group(L, A₀, A₁, A₀₁, l * n).carrier"},
				Conclusion: "«transition»(kummer_pair_class(L, l * n, P)) = " +
					"(kummer_pair_class(L, n) ∘ «powerPair»(l))(P)",
			},
			Unfold(KummerPairGroupDef),
			Simp(Fwd(functions.ComposeApply)),
			Derive(func(b *Argument) {
				P := b.FixAs[_KummerPair]("P")
				member := b.Assume()
				b.Show(
					"the classes are the cosets, and the transition carries the one coset to the other",
					By(
						member,
						mapsInto.At(P),
						onCoset.At(P),
						sourceClasses[2].At(P),
						targetClasses[2].At(b.TermAs[_KummerPair]("«powerPair»(l, P)"))))
			}))
		hom := a.Have(
			"the homomorphism of Kummer pairs descends through the class map of level l·n, which is onto",
			"group_homomorphism(«kummer»(l * n), «kummer»(n), «transition»)",
			By(
				sourceClasses[0],
				onto,
				composeHom,
				square,
				group_homomorphism.FactorThroughSurjectionHom.At(
					sourcePairs, source, target, sourceClass, composite, transition)))
		a.Do(SplitConj(
			Case(
				"the transition is a homomorphism",
				By(hom)),
			Case(
				"on lattice classes it is the l-th power",
				Derive(func(b *Argument) {
					b.FixAs[Set[_KummerPair]]("X")
					inSource := b.Assume()
					P, represented := b.ObtainAs[_KummerPair](
						"choose a Kummer pair whose class is X",
						"∃P:prod(prod(set(A), set(A)), A). X = kummer_pair_class(L, l * n, P) ∧ P ∈ «kummerPairs»(l * n)",
						By(inSource, sourceClasses[1], set_basic.InImage))
					powered := b.TermAs[_KummerPair]("«powerPair»(l, P)")
					poweredIn := b.Have(
						"the powered pair is a Kummer pair of level n",
						"«powerPair»(l, P) ∈ «kummerPairs»(n)",
						BySets(represented, mapsInto.At(P)))
					value := b.Have(
						"the transition of X is the class of the powered pair",
						"«transition»(X) = kummer_pair_class(L, n, «powerPair»(l, P))",
						By(represented, poweredIn, onCoset.At(P), sourceClasses[2].At(P), targetClasses[2].At(powered)))
					first := b.Have(
						"the lattice class of X is the class of the lattice pair of P",
						"image(fst, X) = curve_pair_class(field_ring(L), fst(P))",
						By(Normalized, represented, KummerClassFirstComponents.At(fieldOps, level, P)))
					image := b.Have(
						"the lattice class of the transition of X is the class of the l-th power of that lattice pair",
						"image(fst, «transition»(X)) = curve_pair_class(field_ring(L), «pairPower»(fst(P), l))",
						By(value, KummerClassFirstComponents.At(fieldOps, n, powered), pairs.Fst))
					invertible := b.Have(
						"the lattice pair of P is invertible",
						"«invertible»(fst(P))",
						BySets(represented, KummerPairDef.At(fieldOps, A0, A1, A01, level, P)))
					b.Show(
						"the class of the power is the power of the class",
						Simp(Fwd(curve_degree.CurvePicGroupDef)),
						By(
							datum,
							invertible,
							first,
							image,
							curve_degree.PairClassPow.Read(L).At(A0, A1, A01, t, b.TermAs[_Lattice]("fst(P)"), l)))
				}))))
	}),
	Reading: "Under GeometricKummerPic this is multiplication by l from the (l·n)-torsion of " +
		"the classes of degree zero to the n-torsion, the transition map of the Tate module. At l = " +
		"0 the source is the group of level 0 and every class goes to a class of the structure pair.",
})}
