package kummer_pair

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// KummerPicSequence — forgetting the trivialization maps the Kummer classes
// of level n onto the classes of pairs whose n-th power is trivial, with
// kernel the common units of the charts modulo n-th powers.
var KummerPicSequence = kummerPicSequenceThm{family.Add(registry.ProofEntry{
	Name: "KummerPicSequence",
	Key:  "prop_ab78736d5a474429",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀n:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
		},
		Conclusion: "group_homomorphism(«kummer»(n), «pic», image(fst)) ∧ " +
			"image(image(fst), «kummer»(n).carrier) = group_torsion(«pic», n) ∧ " +
			"(∀X:set(prod(prod(set(A), set(A)), A)). " +
			"    X ∈ «kummer»(n).carrier ⇒ " +
			"    (image(fst, X) = «pic».one ⇔ ∃u:A. «commonUnit»(u) ∧ X = «unitClass»(u))) ∧ " +
			"(∀u v:A. " +
			"    «commonUnit»(u) ∧ «commonUnit»(v) ⇒ " +
			"    «kummer»(n).mul(«unitClass»(u), «unitClass»(v)) = «unitClass»(u * v) ∧ " +
			"    («unitClass»(u) = «unitClass»(v) ⇔ " +
			"        ∃w:A. «commonUnit»(w) ∧ v = monoid_pow(L.mul, L.one, w, n) * u))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n *Expr[Nat],
		datum Fact,
	) {
		fieldOps := a.TermAs[FieldOps[A]]("L")
		fieldRing := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		structural := a.TermAs[_Lattice]("(A₀, A₁)")
		kummerPairGroup := a.TermAs[group.GroupOps[_KummerPair]]("kummer_pair_group(L, A₀, A₁, A₀₁, n)")
		K := a.TermAs[group.GroupOps[Set[_KummerPair]]]("«kummer»(n)")
		pic := a.TermAs[group.GroupOps[Set[_Lattice]]]("«pic»")
		toClass := a.TermAs[Fun[_KummerPair, Set[_KummerPair]]]("kummer_pair_class(L, n)")
		pairClass := a.TermAs[Fun[_Lattice, Set[_Lattice]]]("curve_pair_class(field_ring(L))")
		forget := a.TermAs[Fun[Set[_KummerPair], Set[_Lattice]]]("image(fst)")
		picard := a.Conjuncts(
			GroupPremises(datum, curve_degree.PairClassHomomorphism.Read(L).At(A0, A1, A01, t)),
			"taking a lattice class is a homomorphism",
			"every Picard class has an invertible representative")
		presentation := a.Conjuncts(
			GroupPremises(datum, KummerPresentation.Read(L).At(A0, A1, A01, t, n)),
			"the Kummer pairs form an abelian group",
			"the principal pair map is a homomorphism",
			"the diagonal map is a homomorphism",
			"the principal Kummer pairs form a subgroup",
			"the multiples of a Kummer pair form its coset",
			"the class group is the quotient by the principal Kummer pairs")
		kummer := a.Conjuncts(
			GroupPremises(datum, KummerClassProjection.Read(L).At(A0, A1, A01, t, n)),
			"taking the Kummer class is a homomorphism",
			"each Kummer class is the class of a Kummer pair",
			"the class of a Kummer pair is its coset")
		openedClassMap := a.Unfolded(kummer[0], KummerPairGroupDef)
		invertibles := group_homomorphism.Source.Read(picard[0])
		firstHom := a.Have(
			"the first component of a Kummer pair is multiplicative",
			"group_homomorphism(kummer_pair_group(L, A₀, A₁, A₀₁, n), «pairGroup», fst)",
			group_homomorphism.GroupHomomorphism.Intro(
				Case(
					"the Kummer pairs form a group",
					By(abelian_group.GroupOn.Read(presentation[0]))),
				Case(
					"the invertible pairs form a group",
					By(invertibles)),
				Case(
					"a Kummer pair has an invertible first component",
					Unfold(KummerPairGroupDef),
					Derive(func(b *Argument) {
						P := b.FixAs[_KummerPair]("P")
						member := b.Assume()
						b.Show(
							"read invertibility in the definition of a Kummer pair",
							BySets(member, KummerPairDef.At(fieldOps, A0, A1, A01, n, P)))
					})),
				Case(
					"the first component of a product is the product of the first components",
					Unfold(KummerPairGroupDef),
					Simp(Fwd(pairs.Fst)),
					Derive(func(b *Argument) {
						b.FixAs[_KummerPair]("P")
						b.FixAs[_KummerPair]("Q")
						b.Assume()
						b.Do(Refl())
					}))))
		composite := a.TermAs[Fun[_KummerPair, Set[_Lattice]]]("curve_pair_class(field_ring(L)) ∘ fst")
		composeHom := a.Have(
			"the lattice class of the first component is a homomorphism",
			"group_homomorphism(kummer_pair_group(L, A₀, A₁, A₀₁, n), "+
				"    «pic», "+
				"    curve_pair_class(field_ring(L)) ∘ fst)",
			By(picard[0], group_homomorphism.ComposeHom.Read(firstHom).At(pic, pairClass)))
		agreement := a.Have(
			"the first components of the class of a Kummer pair form the lattice class of its first component",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ kummer_pair_group(L, A₀, A₁, A₀₁, n).carrier"},
				Conclusion: "image(fst, kummer_pair_class(L, n, P)) = (curve_pair_class(field_ring(L)) ∘ fst)(P)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[_KummerPair]("P")
				b.Assume()
				b.Show(
					"forget the trivializations of the class",
					Simp(Fwd(functions.ComposeApply)),
					By(KummerClassFirstComponents.At(fieldOps, n, P)))
			}))
		onto := a.Have(
			"every Kummer class is the class of an element of the group of Kummer pairs",
			"image(kummer_pair_class(L, n), kummer_pair_group(L, A₀, A₁, A₀₁, n).carrier) = "+
				"«kummer»(n).carrier",
			Unfold(KummerPairGroupDef))
		forgetHom := a.Have(
			"forgetting the trivializations descends through the class map",
			"group_homomorphism(«kummer»(n), «pic», image(fst))",
			By(
				kummer[0],
				onto,
				composeHom,
				agreement,
				group_homomorphism.FactorThroughSurjectionHom.At(
					kummerPairGroup, K, pic, toClass, composite, forget)))
		structureIn := a.Have(
			"the structure pair is invertible",
			"«invertible»((A₀, A₁))",
			BySets(group.OneIn.Read(invertibles)))
		identity := a.Have(
			"the identity of the class group is the class of the structure pair",
			"«pic».one = curve_pair_class(field_ring(L), (A₀, A₁))",
			Simp(Fwd(curve_degree.CurvePicGroupDef)),
			Refl())
		lift := a.Have(
			"an invertible pair lifts to level n precisely when its class is n-torsion",
			Statement{
				Binders:    "∀M:prod(set(A), set(A)).",
				Hypotheses: []string{"M ∈ «pairGroup».carrier"},
				Conclusion: "monoid_pow(«pic».mul, «pic».one, curve_pair_class(field_ring(L), M), n) = " +
					"«pic».one ⇔ " +
					"∃f:A. (M, f) ∈ «kummerPairs»(n)",
			},
			Derive(func(b *Argument) {
				M := b.FixAs[_Lattice]("M")
				member := b.Assume()
				power := b.TermAs[_Lattice]("monoid_pow(«pairMul», (A₀, A₁), M, n)")
				powerIn := b.Have(
					"all powers of M remain invertible",
					"«invertible»(monoid_pow(«pairMul», (A₀, A₁), M, n))",
					BySets(member, group.PowIn.Read(invertibles).AsFact().At(M, n)))
				classPower := b.Have(
					"taking classes commutes with the n-th power",
					"monoid_pow(«pic».mul, «pic».one, curve_pair_class(field_ring(L), M), n) = "+
						"curve_pair_class(field_ring(L), monoid_pow(«pairMul», (A₀, A₁), M, n))",
					By(member, group_homomorphism.MapPow.Read(picard[0]).AsFact().At(M, n)))
				trivial := b.Have(
					"the power has trivial class exactly when it is a scaled structure pair",
					"curve_pair_class(field_ring(L), (A₀, A₁)) = "+
						"curve_pair_class(field_ring(L), monoid_pow(«pairMul», (A₀, A₁), M, n)) ⇔ "+
						"∃f:A. "+
						"    f ∈ L.carrier ∧ "+
						"    f ≠ L.zero ∧ "+
						"    monoid_pow(«pairMul», (A₀, A₁), M, n) = lattice_pair_scale(L.mul, f, (A₀, A₁))",
					By(
						datum,
						structureIn,
						powerIn,
						curve_degree.PairClassEqIff.Read(L).At(A0, A1, A01, t, structural, power)))
				generators := b.Have(
					"such an f is exactly a trivialization for M",
					"∀f:A. "+
						"    (M, f) ∈ «kummerPairs»(n) ⇔ "+
						"    f ∈ L.carrier ∧ "+
						"    f ≠ L.zero ∧ "+
						"    monoid_pow(«pairMul», (A₀, A₁), M, n) = lattice_pair_scale(L.mul, f, (A₀, A₁))",
					Derive(func(c *Argument) {
						c.FixAs[A]("f")
						c.Show(
							"read the two coordinates",
							BySets(
								member,
								KummerPairDef.At(fieldOps, A0, A1, A01, n, c.TermAs[_KummerPair]("(M, f)")),
								pairs.Fst,
								pairs.Snd))
					}))
				b.Show(
					"a generator exists precisely when the power class is trivial",
					By(generators, identity, classPower, trivial))
			}))
		repIn := a.Have(
			"membership in the Kummer group means being the class of a Kummer pair",
			"∀X:set(prod(prod(set(A), set(A)), A)). "+
				"    X ∈ «kummer»(n).carrier ⇔ "+
				"    ∃P:prod(prod(set(A), set(A)), A). X = kummer_pair_class(L, n, P) ∧ P ∈ «kummerPairs»(n)",
			By(kummer[1], set_basic.InImage))
		picIn := a.Have(
			"membership in the Picard group means having an invertible representative",
			"∀X:set(prod(set(A), set(A))). "+
				"    X ∈ «pic».carrier ⇔ "+
				"    ∃M:prod(set(A), set(A)). X = curve_pair_class(field_ring(L), M) ∧ M ∈ «pairGroup».carrier",
			By(picard[1], set_basic.InImage, invertible_lattice_pair.InvertiblePairGroupDef))
		rangeOfForget := a.Have(
			"forgetting a trivialization covers exactly the n-torsion classes",
			"image(image(fst), «kummer»(n).carrier) = group_torsion(«pic», n)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(set_basic.Extension)))
				X := b.FixAs[Set[_Lattice]]("X")
				b.Do(Simp(Fwd(set_basic.InImage), Fwd(abelian_torsion.GroupTorsionDef)))
				b.Iff()
				b.Forward(
					"the class of a Kummer pair has n-th power equal to the identity",
					func(c *Argument, projected Fact) {
						Y, atY := c.UnpackAs[Set[_KummerPair]](projected, "Y")
						member := c.Have(
							"Y is a Kummer class",
							"Y ∈ «kummer»(n).carrier",
							By(atY, KummerClassGroupDef))
						exists := c.Have(
							"choose a Kummer pair whose class is Y",
							"∃P:prod(prod(set(A), set(A)), A). Y = kummer_pair_class(L, n, P) ∧ P ∈ «kummerPairs»(n)",
							By(member, repIn.At(Y)))
						P, pair := c.UnpackAs[_KummerPair](exists, "P")
						value := c.Have(
							"X is the class of the first component",
							"X = curve_pair_class(field_ring(L), fst(P))",
							By(atY, pair, KummerClassFirstComponents.At(fieldOps, n, P)))
						coordinates := c.Have(
							"the two components exhibit a lift of this invertible pair",
							"fst(P) ∈ «pairGroup».carrier ∧ (fst(P), snd(P)) ∈ «kummerPairs»(n)",
							BySets(pair, KummerPairDef.At(fieldOps, A0, A1, A01, n, P), pairs.PairEta.At(P)))
						torsion := c.Have(
							"its class is killed by n",
							"X ∈ «pic».carrier ∧ monoid_pow(«pic».mul, «pic».one, X, n) = «pic».one",
							By(coordinates, lift.At(c.TermAs[_Lattice]("fst(P)")), picIn.At(X), value))
						c.Show(
							"X belongs to the torsion subgroup",
							BySets(torsion))
					})
				b.Backward(
					"a torsion class admits a Kummer trivialization",
					func(c *Argument, inTorsion Fact) {
						torsion := c.Have(
							"X lies in the Picard group and has trivial n-th power",
							"X ∈ «pic».carrier ∧ monoid_pow(«pic».mul, «pic».one, X, n) = «pic».one",
							BySets(inTorsion))
						exists := c.Have(
							"choose a lattice pair representing X",
							"∃M:prod(set(A), set(A)). X = curve_pair_class(field_ring(L), M) ∧ M ∈ «pairGroup».carrier",
							By(torsion, picIn.At(X)))
						M, pair := c.UnpackAs[_Lattice](exists, "M")
						trivialized := c.Have(
							"M has a trivialization",
							"∃f:A. (M, f) ∈ «kummerPairs»(n)",
							By(pair, torsion, lift.At(M)))
						_, member := c.UnpackAs[A](trivialized, "f")
						P := c.TermAs[_KummerPair]("(M, f)")
						Y := c.TermAs[Set[_KummerPair]]("kummer_pair_class(L, n, (M, f))")
						inK := c.Have(
							"the chosen trivialization defines a Kummer class",
							"kummer_pair_class(L, n, (M, f)) ∈ «kummer»(n).carrier",
							By(member, repIn.At(Y)))
						c.Show(
							"that Kummer class projects to X",
							Witness(Y),
							By(inK, pair, KummerClassFirstComponents.At(fieldOps, n, P), pairs.Fst, KummerClassGroupDef))
					})
			}))
		charts := a.Have(
			"both structure charts are subrings of the field",
			"subring(field_ring(L), A₀) ∧ subring(field_ring(L), A₁)",
			By(datum, invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)))
		fixed := a.Have(
			"a common unit is a field unit fixing the structure pair",
			"∀u:A. "+
				"    «commonUnit»(u) ⇔ "+
				"    u ∈ L.carrier ∧ u ≠ L.zero ∧ lattice_pair_scale(L.mul, u, (A₀, A₁)) = (A₀, A₁)",
			By(charts, invertible_lattice_pair.CommonUnitsFixStructurePair.Read(L).AsFact().At(A0, A1)))
		structurePairs := a.Have(
			"the trivializations of the structure pair are exactly the common units",
			"∀u:A. «commonUnit»(u) ⇔ ((A₀, A₁), u) ∈ «kummerPairs»(n)",
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				b.Show(
					"the n-th power of the structure pair is the structure pair",
					BySets(
						fixed.At(u),
						structureIn,
						group.OnePow.Read(invertibles).At(n),
						KummerPairDef.At(fieldOps, A0, A1, A01, n, b.TermAs[_KummerPair]("((A₀, A₁), u)")),
						pairs.Fst,
						pairs.Snd))
			}))
		identityMember := a.Have(
			"the structure pair lies in the identity class",
			"(A₀, A₁) ∈ «pic».one",
			By(
				identity,
				structureIn,
				datum,
				curve_degree.PairClassEqIff.Read(L).At(A0, A1, A01, t, structural, structural),
				curve_degree.InPairClass.At(fieldRing, structural, structural)))
		classThrough := a.Have(
			"a Kummer class is the class of each of its members",
			Statement{
				Binders:    "∀X:set(prod(prod(set(A), set(A)), A)). ∀Q:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"X ∈ «kummer»(n).carrier", "Q ∈ X"},
				Conclusion: "Q ∈ «kummerPairs»(n) ∧ X = kummer_pair_class(L, n, Q)",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[Set[_KummerPair]]("X")
				Q := b.FixAs[_KummerPair]("Q")
				members := b.Assume()
				exists := b.Have(
					"X is the class of a Kummer pair",
					"∃P:prod(prod(set(A), set(A)), A). X = kummer_pair_class(L, n, P) ∧ P ∈ «kummerPairs»(n)",
					By(members, repIn.At(X)))
				P, atP := b.UnpackAs[_KummerPair](exists, "P")
				b.Show(
					"Q determines the same class",
					By(datum, members, atP, KummerClassOfMember.Read(L).At(A0, A1, A01, t, n, P, Q)))
			}))
		kernel := a.Have(
			"the kernel consists of the classes of the structure pair with a common unit as trivialization",
			Statement{
				Binders:    "∀X:set(prod(prod(set(A), set(A)), A)).",
				Hypotheses: []string{"X ∈ «kummer»(n).carrier"},
				Conclusion: "image(fst, X) = «pic».one ⇔ ∃u:A. «commonUnit»(u) ∧ X = «unitClass»(u)",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[Set[_KummerPair]]("X")
				member := b.Assume()
				b.Iff()
				b.Forward(
					"a trivial lattice class has a member whose lattice pair is the structure pair",
					func(c *Argument, trivial Fact) {
						inImage := c.Have(
							"the structure pair occurs among the first components",
							"(A₀, A₁) ∈ image(fst, X)",
							By(Normalized, identityMember, trivial))
						exists := c.Have(
							"choose an element of X with the structure pair as first component",
							"∃Q:prod(prod(set(A), set(A)), A). (A₀, A₁) = fst(Q) ∧ Q ∈ X",
							By(inImage, set_basic.InImage))
						Q, hasFirst := c.UnpackAs[_KummerPair](exists, "Q")
						same := c.Have(
							"Q represents X",
							"Q ∈ «kummerPairs»(n) ∧ X = kummer_pair_class(L, n, Q)",
							By(member, hasFirst, classThrough.At(X, Q)))
						form := c.Have(
							"Q is the structure pair with its own second component",
							"Q = ((A₀, A₁), snd(Q))",
							By(Normalized, hasFirst, pairs.PairEta.At(Q)))
						u := c.TermAs[A]("snd(Q)")
						c.Show(
							"this second component is a common unit",
							Witness(u),
							By(Normalized, same, form, structurePairs.At(u)))
					})
				b.Backward(
					"forgetting a unit trivialization gives the class of the structure pair",
					func(c *Argument, represented Fact) {
						_, atUnit := c.UnpackAs[A](represented, "u")
						c.Show(
							"the lattice class is the identity",
							By(
								atUnit,
								identity,
								KummerClassFirstComponents.At(fieldOps, n, c.TermAs[_KummerPair]("((A₀, A₁), u)")),
								pairs.Fst))
					})
			}))
		unitClasses := a.Have(
			"the classes of the common units multiply as the units "+
				"do and agree exactly for units differing by an n-th power",
			Statement{
				Binders:    "∀u v:A.",
				Hypotheses: []string{"«commonUnit»(u)", "«commonUnit»(v)"},
				Conclusion: "«kummer»(n).mul(«unitClass»(u), «unitClass»(v)) = «unitClass»(u * v) ∧ " +
					"(«unitClass»(u) = «unitClass»(v) ⇔ " +
					"    ∃w:A. «commonUnit»(w) ∧ v = monoid_pow(L.mul, L.one, w, n) * u)",
			},
			Derive(func(b *Argument) {
				u, v := b.FixAs[A]("u"), b.FixAs[A]("v")
				bothUnits := b.Assume()
				U, V := b.TermAs[_KummerPair]("((A₀, A₁), u)"), b.TermAs[_KummerPair]("((A₀, A₁), v)")
				pairsIn := b.Have(
					"both common units trivialize the structure pair",
					"((A₀, A₁), u) ∈ «kummerPairs»(n) ∧ ((A₀, A₁), v) ∈ «kummerPairs»(n)",
					By(bothUnits, structurePairs.At(u), structurePairs.At(v)))
				product := b.Have(
					"the product of the structure pair with itself is the structure pair",
					"«pairMul»((A₀, A₁), (A₀, A₁)) = (A₀, A₁)",
					BySets(structureIn, group.LeftIdentityOn.Read(invertibles).AsFact().At(structural)))
				productClass := b.Have(
					"the class of the product has trivialization u times v",
					"«kummer»(n).mul(«unitClass»(u), «unitClass»(v)) = «unitClass»(u * v)",
					By(
						pairsIn,
						product,
						group_homomorphism.MapMul.Read(openedClassMap).AsFact().At(U, V),
						pairs.Fst,
						pairs.Snd))
				multiples := b.Have(
					"the two classes agree exactly when the one pair lies in the class of the other",
					"«unitClass»(u) = «unitClass»(v) ⇔ ((A₀, A₁), v) ∈ «unitClass»(u)",
					By(datum, pairsIn, KummerClassOfMember.Read(L).At(A0, A1, A01, t, n, U, V)))
				unitMultiple := b.Have(
					"a member of the class scales the structure pair, which "+
						"only a common unit fixes, and multiplies u by an n-th power",
					"((A₀, A₁), v) ∈ «unitClass»(u) ⇔ ∃w:A. «commonUnit»(w) ∧ v = monoid_pow(L.mul, L.one, w, n) * u",
					Simp(
						Fwd(KummerPairClassDef),
						Fwd(equivalence.InClass),
						Fwd(KummerPairMultipleDef),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd)),
					By(fixed))
				b.Show(
					"the scalar relating the two trivializations is itself a common unit",
					By(productClass, multiples, unitMultiple))
			}))
		a.Show(
			"the forgetful homomorphism has the n-torsion as image and the stated unit kernel",
			By(forgetHom, rangeOfForget, kernel, unitClasses))
	}),
	Reading: "Together the conjuncts are the exact sequence from the common units modulo n-th " +
		"powers to the Kummer classes to the n-torsion of the class group of pairs. At n = 0 " +
		"every class of pairs is in the image and the kernel is the whole group of common units. " +
		"The class group here is of all invertible pairs: no degree, and so no curve, is needed.",
})}

// KummerPicClosedConstants — on a curve over the line whose constants are
// algebraically closed, for n positive, forgetting the trivialization
// identifies the Kummer classes of level n with the classes of degree zero
// whose n-th power is trivial. Every common unit, a nonzero constant, is an
// n-th power, so the kernel of KummerPicSequence is trivial; and a class of
// pairs killed by n has degree zero, so the image, the n-torsion of the
// classes, is the n-torsion of Pic⁰, the Picard group restricted to the
// classes of degree zero (abelian_torsion.RestrictGroupTorsion).
var KummerPicClosedConstants = kummerPicClosedConstantsThm{family.Add(registry.ProofEntry{
	Name: "KummerPicClosedConstants",
	Key:  "prop_ae3c03bd51b87831",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀n:num.",
		Hypotheses: []string{
			"«curve»",
			"0 < n",
			"algebraically_closed_field(restrict_field(L, k))",
		},
		Conclusion: "group_isomorphism(«kummer»(n), " +
			"    restrict_group(«picZero», group_torsion(«picZero», n)), " +
			"    image(fst))",
		Abbrev: Abbrev{
			{Name: "curve", Text: "curve_over_line(L, k, t, A₀, A₁, A₀₁)"},
			{Name: "picZero", Text: "curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁)"},
			{Name: "picPower", Text: "monoid_pow(«pic».mul, «pic».one)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n *Expr[Nat],
		curve, positive, closed Fact,
	) {
		fieldOps := a.TermAs[FieldOps[A]]("L")
		pic := a.TermAs[group.GroupOps[Set[_Lattice]]]("«pic»")
		kummer := a.TermAs[group.GroupOps[Set[_KummerPair]]]("«kummer»(n)")
		forget := a.TermAs[Fun[Set[_KummerPair], Set[_Lattice]]]("image(fst)")
		charts := a.Have(
			"the curve has biaffine charts in the function field",
			"A₀₁ ⊆ L.carrier ∧ biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
			By(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		line := algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)
		intersection := a.Have(
			"the common functions are precisely the constants",
			"subfield(L, k) ∧ A₀ ∩ A₁ = k",
			By(curve, line))
		constantsField := a.Have(
			"the constants carry their induced field structure",
			"field_on(restrict_field(L, k))",
			By(curve, line))
		commonRing := a.Have(
			"the ring of common functions is the ring of the constant field",
			"restrict_ring(field_ring(L), A₀ ∩ A₁) = field_ring(restrict_field(L, k))",
			By(Normalized, intersection, field.RestrictFieldRing.At(fieldOps, k)))
		commonUnits := a.Have(
			"the common units are the nonzero constants",
			"∀v:A. «commonUnit»(v) ⇔ v ∈ k ∧ v ≠ L.zero",
			By(constantsField, commonRing, field.UnitIffNonzeroOn.Read(constantsField), field.RestrictFieldDef))
		oneUnit := a.Have(
			"one is a common unit",
			"«commonUnit»(L.one)",
			By(commonUnits, intersection, field.SubfieldOne.At(fieldOps, k), field.OneNotZeroOn.Read(L)))
		divisible := a.Have(
			"each common unit has an n-th root among the common units",
			"∀v:A. «commonUnit»(v) ⇒ ∃w:A. «commonUnit»(w) ∧ monoid_pow(L.mul, L.one, w, n) = v",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				unit := b.Assume()
				b.Show(
					"take a root in the algebraically closed constant field",
					By(
						constantsField,
						closed,
						positive,
						commonUnits,
						unit,
						algebraic_closure.NthRootInClosedField.Read(constantsField).AsFact().At(v, n),
						field.RestrictFieldDef))
			}))
		sequence := KummerPicSequence.Read(L).At(A0, A1, A01, t, n)
		projection := a.Have(
			"the forgetful map covers all n-torsion in the full Picard group",
			"group_homomorphism(«kummer»(n), «pic», image(fst)) ∧ "+
				"image(image(fst), «kummer»(n).carrier) = group_torsion(«pic», n)",
			By(charts, sequence))
		unitTrivial := a.Have(
			"every common unit defines the trivial Kummer class",
			"∀v:A. «commonUnit»(v) ⇒ «unitClass»(L.one) = «unitClass»(v)",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				unit := b.Assume()
				_, root := b.ObtainAs[A](
					"take a common-unit n-th root of v",
					"∃w:A. «commonUnit»(w) ∧ monoid_pow(L.mul, L.one, w, n) = v",
					By(unit, divisible.At(v)))
				inField := b.Have(
					"v lies in the function field",
					"v ∈ L.carrier",
					BySets(commonUnits, intersection, unit, field.SubfieldSubset.At(fieldOps, k)))
				product := b.Have(
					"the n-th power of w times one equals v",
					"v = L.mul(monoid_pow(L.mul, L.one, w, n), L.one)",
					By(
						Normalized,
						root,
						inField,
						comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))).AsFact().At(v)))
				criterion := b.Have(
					"the two unit classes agree exactly when their ratio is an n-th power",
					"«unitClass»(L.one) = «unitClass»(v) ⇔ "+
						"∃z:A. «commonUnit»(z) ∧ v = L.mul(monoid_pow(L.mul, L.one, z, n), L.one)",
					By(charts, oneUnit, unit, sequence))
				b.Show(
					"w witnesses the equality of the two unit classes",
					By(root, product, criterion))
			}))
		kernel := a.Have(
			"a Kummer class over the trivial Picard class is one",
			Statement{
				Binders:    "∀X:set(prod(prod(set(A), set(A)), A)).",
				Hypotheses: []string{"X ∈ «kummer»(n).carrier", "image(fst, X) = «pic».one"},
				Conclusion: "X = «kummer»(n).one",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[_KummerPair]]("X")
				given := b.Assume()
				unitClass := b.Have(
					"the kernel is represented by a common-unit trivialization",
					"∃v:A. «commonUnit»(v) ∧ X = «unitClass»(v)",
					By(charts, given, sequence))
				b.Show(
					"all these classes equal the class of one",
					By(unitClass, unitTrivial, KummerClassGroupDef.At(fieldOps, A0, A1, A01, n)))
			}))
		iso := a.Have(
			"forgetting the trivialization identifies the Kummer group with its image",
			"group_isomorphism(«kummer»(n), "+
				"    restrict_group(«pic», image(image(fst), «kummer»(n).carrier)), "+
				"    image(fst))",
			By(projection, kernel, group_homomorphism.IsomorphismOntoImage.At(kummer, pic, forget)))
		torsionIn := a.Have(
			"every positive n-torsion class has degree zero",
			"group_torsion(«pic», n) ⊆ «picZero».carrier",
			Unfold(set_basic.SubsetDef),
			By(curve, positive, curve_degree.TorsionInPicZero.Read(L).AsFact().At(k, A0, A1, A01, t, n)))
		included := a.Have(
			"the classes of degree zero are classes of the curve",
			"«picZero».carrier ⊆ «pic».carrier",
			By(curve, curve_degree.PicGroups.Read(L).At(k, A0, A1, A01, t), group.SubgroupSubset))
		restricted := a.Have(
			"Pic⁰ is the Picard group restricted to the classes of degree zero",
			"«picZero» = restrict_group(«pic», «picZero».carrier)",
			Simp(
				Fwd(curve_degree.CurvePicZeroGroupDef),
				Fwd(curve_degree.CurvePicGroupDef),
				Fwd(group.RestrictGroupDef)),
			Refl())
		torsion := a.Have(
			"the n-torsion of the Picard group, all of degree zero, is the n-torsion of Pic⁰",
			"group_torsion(«pic», n) = group_torsion(«picZero», n)",
			By(
				torsionIn,
				included,
				restricted,
				abelian_torsion.RestrictGroupTorsion.At(pic, a.TermAs[Set[Set[_Lattice]]]("«picZero».carrier"), n)))
		target := a.Have(
			"restriction to the image is the degree-zero n-torsion group",
			"restrict_group(«pic», image(image(fst), «kummer»(n).carrier)) = "+
				"restrict_group(«picZero», group_torsion(«picZero», n))",
			By(projection, torsion, restricted, group.RestrictGroupDef))
		a.Show(
			"identify the target of the forgetful isomorphism",
			By(iso, target))
	}),
})}

// GeometricKummerPic — on the geometric curve, for n positive, forgetting
// the trivialization identifies the Kummer classes of level n with the
// classes of degree zero whose n-th power is trivial: the geometric charts
// present a curve over the line whose constants, the algebraic elements,
// are algebraically closed, and KummerPicClosedConstants applies.
var GeometricKummerPic = geometricKummerPicThm{family.Add(registry.ProofEntry{
	Name: "GeometricKummerPic",
	Key:  "prop_76c7b49594773a55",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num.",
		Hypotheses: []string{
			"0 < n",
		},
		Conclusion: "group_isomorphism(«geometricKummer»(n), «geometricPicZeroTorsion»(n), image(fst))",
	}, func(
		a *Argument,
		x Fact,
		n *Expr[Nat],
		positive Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		geometric := a.Conjuncts(
			GroupPremises(
				fieldK, smooth, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
			"the geometric field is a subfield of M",
			"so its function field is a field",
			"and the geometric charts are a curve over the line of the algebraic constants",
			"the overlap lies in the geometric field",
			"and the charts are biaffine")
		subfield := a.Have(
			"the original constants lie in M",
			"subfield(X.ambient, X.constants)",
			By(
				M,
				closed,
				fieldK,
				smooth,
				curve_constant_extension.CurveChartsInField.At(ambient, K, k, A0, A1, A01, t)))
		closedField := a.Have(
			"the algebraic constants are algebraically closed",
			"algebraically_closed_field(«closedConstantField»)",
			By(
				closed,
				subfield,
				algebraic_closure.AlgebraicElementsClosed.Read(M).AsFact().At(k),
				algebraic_closure.AlgebraicallyClosedDef.At(
					a.TermAs[FieldOps[A]]("«closedConstantField»")),
				field.RestrictFieldDef))
		a.Show(
			"apply the Kummer isomorphism for curves with algebraically closed constants",
			By(
				geometric[1],
				field.RestrictFieldRing.At(ambient, a.TermAs[Set[A]]("«geometricField»")),
				geometric[2],
				closedField,
				positive,
				KummerPicClosedConstants.Read(geometric[1]).At(
					constants,
					a.TermAs[Set[A]]("«geometricChart0»"),
					a.TermAs[Set[A]]("«geometricChart1»"),
					a.TermAs[Set[A]]("«geometricOverlap»"),
					t,
					n)))
	}),
	Reading: "n may be divisible by the characteristic: the constants are " +
		"algebraically closed, so every nonzero constant u is an n-th power, a root of Xⁿ " +
		"− u. At n = 0 the statement would fail, the kernel being all the nonzero " +
		"constants. The target is the subgroup of the group of classes of degree zero cut " +
		"by the n-th power; that it is a subgroup is part of what the isomorphism asserts.",
})}
