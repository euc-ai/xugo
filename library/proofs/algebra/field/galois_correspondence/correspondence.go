// correspondence.go — the Galois correspondence: the subfields between K
// and a Galois extension and the subgroups of its automorphisms, each
// determining the other and reversing inclusion; restriction to a normal
// intermediate field, normal intermediate fields answering to normal
// subgroups; and the quotient by the automorphisms fixing such a field.

package galois_correspondence

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CorrespondenceFixed — an intermediate field of a Galois extension is
// the field fixed by the automorphisms fixing it: M is Galois over E as
// well, and the automorphisms of a finite Galois extension fix exactly
// its base.
var CorrespondenceFixed = correspondenceFixedThm{family.Add(registry.ProofEntry{
	Name: "CorrespondenceFixed",
	Key:  "prop_1c21bdfb786126fa",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E M:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"subfield(L, M)",
			"K ⊆ E",
			"E ⊆ M",
			"galois_over(L, K, M)",
		},
		Conclusion: "fixed_field(M, field_automorphisms(L, E, M)) = E",
	},
		func(a *Argument, L field.FieldFact[on.L], K, E, M *Expr[Set[A]], tower Fact) {
			galois := a.Have(
				"M is Galois over the intermediate field E",
				"galois_over(L, E, M)",
				By(tower, GaloisTower.Read(L).At(K, E, M)))
			finiteNormalSeparable := a.Unfolded(galois, GaloisOverDef)
			a.Show(
				"the automorphisms fixing E fix exactly E, M being finite and Galois over E",
				By(tower, finiteNormalSeparable, galois, GaloisIffFixed.Read(L).At(E, M)))
		}),
})}

// CorrespondenceAutomorphisms — a subgroup of the Galois group of a finite
// extension is the group fixing its fixed field, which lies between: this
// half of the Galois correspondence needs no Galois hypothesis. H is a group
// of permutations inside the finite Aut_K(M) (field_automorphism.GaloisGroupSubgroup),
// so it is finite, its fixed field F lies between K and M as every member of
// H fixes K, and Artin's theorem makes H the group fixing F.
var CorrespondenceAutomorphisms = correspondenceAutomorphismsThm{family.Add(registry.ProofEntry{
	Name: "CorrespondenceAutomorphisms",
	Key:  "prop_ee15c3d3a344a39e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀H:set(permutation(A)).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"K ⊆ M",
			"finite_extension(L, K, M)",
			"subgroup(galois_group(L, K, M), H)",
		},
		Conclusion: "subfield(L, fixed_field(M, H)) ∧ " +
			"K ⊆ fixed_field(M, H) ∧ " +
			"fixed_field(M, H) ⊆ M ∧ " +
			"field_automorphisms(L, fixed_field(M, H), M) = H",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			H *Expr[Set[Permutation[A]]],
			setting Fact,
		) {
			autK := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, K, M)")
			opened := a.Conjuncts(
				a.Have(
					"H is a group of permutations made of automorphisms of M fixing K",
					"subgroup(permutation_group, H) ∧ H ⊆ field_automorphisms(L, K, M)",
					By(setting, field_automorphism.GaloisGroupSubgroup.At(a.TermAs[FieldOps[A]]("L"), K, M, H))),
				"H is a group of permutations",
				"H lies in Aut_K(M)")
			subgroupH, inAutK := opened[0], opened[1]
			finiteH := a.Have(
				"H is finite, inside the finite group Aut_K(M)",
				"finite(H)",
				By(
					setting,
					inAutK,
					field_automorphism.AutomorphismsBound.Read(L).At(K, M),
					finite_set.FiniteSubset.At(H, autK)))
			subfieldF := a.Have(
				"the fixed field F of H is a subfield",
				"subfield(L, fixed_field(M, H))",
				By(setting, inAutK, field_automorphism.FixedFieldSubfield.Read(L).At(K, M, H)))
			between := a.Have(
				"F lies between K and M: H lies among the automorphisms "+
					"fixing K, so F holds their fixed field, which holds K",
				"K ⊆ fixed_field(M, H) ∧ fixed_field(M, H) ⊆ M",
				BySets(
					setting,
					inAutK,
					field_automorphism.SubfieldFixed.Read(L).At(K, M),
					field_automorphism.FixedFieldAntitone.At(M, H, autK),
					field_automorphism.FixedFieldDef.At(M, H)))
			a.Show(
				"Artin: the automorphisms fixing F are exactly H",
				By(
					setting,
					subgroupH,
					subfieldF,
					between,
					finiteH,
					inAutK,
					field_automorphism.ArtinAutomorphisms.Read(L).At(K, M, H)))
		}),
})}

// CorrespondenceAntitone — for M Galois over K, a field F between K and
// M, and any subset E of M, E lies in F exactly when the automorphisms of
// M fixing F lie among those fixing E: a Galois connection whose
// intermediate fields are closed.
var CorrespondenceAntitone = correspondenceAntitoneThm{family.Add(registry.ProofEntry{
	Name: "CorrespondenceAntitone",
	Key:  "prop_d199c2a4aad391fc",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E F M:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"E ⊆ M",
			"subfield(L, F)",
			"K ⊆ F",
			"F ⊆ M",
			"galois_over(L, K, M)",
		},
		Conclusion: "E ⊆ F ⇔ field_automorphisms(L, F, M) ⊆ field_automorphisms(L, E, M)",
	},
		func(a *Argument, L field.FieldFact[on.L], K, E, F, M *Expr[Set[A]], tower Fact) {
			autE := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, E, M)")
			autF := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, F, M)")
			a.Iff()
			a.Forward(
				"an automorphism fixing F fixes its subset E",
				Cite(field_automorphism.AutomorphismsAntitone.Read(L)))
			a.Backward(
				"the smaller group fixes the larger field, and the "+
					"intermediate field F is the field its group fixes",
				func(b *Argument, fewer Fact) {
					b.Show(
						"E lies in the field Aut_E(M) fixes, inside the field the smaller group Aut_F(M) fixes, which is F",
						BySets(
							tower,
							fewer,
							field_automorphism.FixedFieldAntitone.At(M, autF, autE),
							field_automorphism.SubfieldFixed.Read(L).At(E, M),
							CorrespondenceFixed.Read(L).At(K, F, M)))
				})
		}),
})}

// CorrespondenceDegree — the group fixing an intermediate field E has
// [M : E] members, and [E : K] is its index. M is Galois over E as over
// K, so Aut_E(M) and Aut_K(M) have [M : E] and [M : K] members; Lagrange
// makes |Aut_K(M)| the order of Aut_E(M) times the index, the tower law
// makes [M : K] = [E : K] · [M : E], and [M : E] cancels.
var CorrespondenceDegree = correspondenceDegreeThm{family.Add(registry.ProofEntry{
	Name: "CorrespondenceDegree",
	Key:  "prop_13a10bebd02d44f5",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E M:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"subfield(L, M)",
			"K ⊆ E",
			"E ⊆ M",
			"galois_over(L, K, M)",
		},
		Conclusion: "card(field_automorphisms(L, E, M)) = extension_degree(L, E, M) ∧ " +
			"card(left_cosets(permutation_compose, " +
			"        field_automorphisms(L, K, M), " +
			"        field_automorphisms(L, E, M))) = " +
			"extension_degree(L, K, E)",
	},
		func(a *Argument, L field.FieldFact[on.L], K, E, M *Expr[Set[A]], tower Fact) {
			autE := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, E, M)")
			degreeKE := a.TermAs[Nat]("extension_degree(L, K, E)")
			degreeEM := a.TermAs[Nat]("extension_degree(L, E, M)")
			index := a.TermAs[Nat](
				"card( " +
					"    left_cosets(permutation_compose, field_automorphisms(L, K, M), field_automorphisms(L, E, M)))")
			galoisE := a.Have(
				"M is Galois over the intermediate field E",
				"galois_over(L, E, M)",
				By(tower, GaloisTower.Read(L).At(K, E, M)))
			kInM := a.Have(
				"K lies in M",
				"K ⊆ M",
				BySets(tower))
			finite := a.Have(
				"M is finite over K, being Galois",
				"finite_extension(L, K, M)",
				By(tower, GaloisOverDef))
			finiteTower := a.Have(
				"so both steps of the tower K ⊆ E ⊆ M are finite",
				"finite_extension(L, K, E) ∧ finite_extension(L, E, M)",
				By(tower, finite, field_extension.TowerFinite.Read(L).At(K, E, M)))
			countE := a.Have(
				"M is Galois over E, so Aut_E(M) has [M : E] members",
				"card(field_automorphisms(L, E, M)) = extension_degree(L, E, M)",
				By(tower, finiteTower, galoisE, GaloisIffCard.Read(L).At(E, M)))
			countK := a.Have(
				"M is Galois over K, so Aut_K(M) has [M : K] members",
				"card(field_automorphisms(L, K, M)) = extension_degree(L, K, M)",
				By(tower, kInM, finite, GaloisIffCard.Read(L).At(K, M)))
			degrees := a.Have(
				"the degrees multiply along the tower",
				"extension_degree(L, K, M) = extension_degree(L, K, E) * extension_degree(L, E, M)",
				By(tower, finiteTower, field_extension.TowerLaw.Read(L).At(K, E, M)))
			groupK := a.Have(
				"the automorphisms fixing K form a group",
				"group_on(galois_group(L, K, M))",
				Cite(field_automorphism.GaloisGroupOn.Read(L)))
			lagrange := a.Have(
				"Lagrange in the finite group Aut_K(M): its order is the order of Aut_E(M) times the index",
				"card(field_automorphisms(L, K, M)) = "+
					"card(field_automorphisms(L, E, M)) * "+
					"card( "+
					"    left_cosets(permutation_compose, field_automorphisms(L, K, M), field_automorphisms(L, E, M)))",
				By(
					tower,
					kInM,
					finite,
					field_automorphism.AutomorphismsTowerSubgroup.Read(L).At(K, E, M),
					field_automorphism.AutomorphismsBound.Read(L).At(K, M),
					quotient_group.LagrangeIndex.Read(groupK).At(autE)))
			positive := a.Have(
				"the degree [M : E] is positive",
				"0 < extension_degree(L, E, M)",
				By(tower, finiteTower, field_extension.ExtensionDegreePositive.Read(L).At(E, M)))
			indexDegree := a.Have(
				"so [M : E] · index = [M : K] = [E : K] · [M : E], and cancelling [M : E] leaves the index [E : K]",
				"card(left_cosets(permutation_compose, "+
					"        field_automorphisms(L, K, M), "+
					"        field_automorphisms(L, E, M))) = "+
					"extension_degree(L, K, E)",
				By(
					positive,
					countE,
					lagrange,
					countK,
					degrees,
					nat_arith.MulSym.At(degreeKE, degreeEM),
					nat_arith.MulEqLCancel.At(degreeEM, index, degreeKE),
					nat_order.PosIffNonzero.At(degreeEM)))
			a.Show(
				"Aut_E(M) has [M : E] members and index [E : K]",
				By(countE, indexDegree))
		}),
})}

// RestrictionInto — an automorphism fixing K carries a normal
// intermediate field into itself: it sends a member x of E to a root of
// x's minimal polynomial, which splits over E, and every root of a
// polynomial split over E lies in E.
var RestrictionInto = restrictionIntoThm{family.Add(registry.ProofEntry{
	Name: "RestrictionInto",
	Key:  "prop_551b2c543c9967cd",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E M:set(A). ∀p:permutation(A). ∀x:A.",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"subfield(L, M)",
			"K ⊆ E",
			"E ⊆ M",
			"finite_extension(L, K, E)",
			"normal_over(L, K, E)",
			"p ∈ field_automorphisms(L, K, M)",
			"x ∈ E",
		},
		Conclusion: "permutation_map(p, x) ∈ E",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, E, M *Expr[Set[A]],
			p *Expr[Permutation[A]],
			x *Expr[A],
			tower Fact,
		) {
			l := a.TermAs[FieldOps[A]]("L")
			m, minimal := a.LetAs[Fun[Nat, A]]("m", "minimal_polynomial(L, K, x)")
			inclusions := a.Have(
				"K lies in M, and x lies both in M and in L",
				"K ⊆ M ∧ x ∈ M ∧ M ⊆ L.carrier ∧ x ∈ L.carrier",
				BySets(tower, field.SubfieldSubset.At(l, M)))
			algebraic := a.Have(
				"E is finite over K, so its member x is algebraic over K",
				"algebraic_over(L, K, x)",
				By(tower, algebraic_element.FiniteExtensionAlgebraic.Read(L).At(K, E, x)))
			minimalData := a.Have(
				"the minimal polynomial is monic, has coefficients in K, and vanishes at x",
				"polynomial_over(K, m) ∧ polynomial_monic(m) ∧ polynomial_eval(m, x) = L.zero",
				By(
					minimal,
					tower,
					inclusions,
					algebraic,
					algebraic_element.MinimalPolynomialSpec.Read(L).AsFact().At(K, x)))
			polynomialData := a.Have(
				"m is a nonzero polynomial over E that splits there by normality",
				"polynomial_over(E, m) ∧ m ≠ vec_zero ∧ polynomial_splits(restrict_ring(field_ring(L), E), m)",
				By(
					minimal,
					tower,
					algebraic,
					minimalData,
					polynomial.MonicNonzero.Read(integral_domain.FieldIntegralDomain.Read(L)).At(m),
					polynomial.PolynomialOverMono.At(a.TermAs[A]("L.zero"), K, E, m),
					NormalIffMinimalPolynomial.Read(L).At(K, E)))
			imageRoot := a.Have(
				"p carries x to a root of m in the ambient field",
				"permutation_map(p, x) ∈ polynomial_roots(L.carrier, m)",
				Simp(Fwd(polynomial_roots.PolynomialRootsDef)),
				BySets(
					tower,
					inclusions,
					minimalData,
					field_automorphism.AutomorphismMapsInto.At(l, K, M, p, x),
					field_automorphism.AutomorphismPermutesRoots.Read(L).At(K, M, m, p, x)))
			a.Show(
				"every ambient root of a nonzero polynomial splitting over E lies in E",
				BySets(tower, polynomialData, imageRoot, At(Read(separable_polynomial.SplitsExtension, L), E, m)))
		}),
})}

// RestrictionAutomorphism — restricted to a normal intermediate field E,
// an automorphism of M fixing K is an automorphism of E fixing K: it
// carries E into E, and a map of the finite extension E into itself that
// fixes K is onto.
var RestrictionAutomorphism = restrictionAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "RestrictionAutomorphism",
	Key:  "prop_b203b62fb2566b70",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E M:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"subfield(L, M)",
			"K ⊆ E",
			"E ⊆ M",
			"finite_extension(L, K, E)",
			"normal_over(L, K, E)",
			"p ∈ field_automorphisms(L, K, M)",
		},
		Conclusion: "permutation_restrict(E, p) ∈ field_automorphisms(L, K, E) ∧ " +
			"(∀x:A. x ∈ E ⇒ permutation_map(permutation_restrict(E, p), x) = permutation_map(p, x))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, E, M *Expr[Set[A]],
			p *Expr[Permutation[A]],
			tower Fact,
		) {
			l := a.TermAs[FieldOps[A]]("L")
			f := a.TermAs[Fun[A, A]]("permutation_map(p)")
			into := a.Have(
				"p carries the normal intermediate field E into itself",
				"∀x:A. x ∈ E ⇒ permutation_map(p, x) ∈ E",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					inE := b.Assume()
					b.Show(
						"normality keeps the image of x in E",
						By(tower, inE, RestrictionInto.Read(L).At(K, E, M, p, x)))
				}))
			inAut := a.Have(
				"p is an automorphism over K",
				"p ∈ field_automorphisms(L, K, M)",
				By(tower))
			operations := a.Simplified(inAut, Fwd(field_automorphism.FieldAutomorphismsDef))
			maps := a.Have(
				"p preserves sums and products on E, fixes one, and fixes K pointwise",
				"(∀x y:A. "+
					"    x ∈ E ∧ y ∈ E ⇒ "+
					"    permutation_map(p, x + y) = permutation_map(p, x) + permutation_map(p, y)) ∧ "+
					"(∀x y:A. "+
					"    x ∈ E ∧ y ∈ E ⇒ "+
					"    permutation_map(p, x * y) = permutation_map(p, x) * permutation_map(p, y)) ∧ "+
					"permutation_map(p, L.one) = L.one ∧ "+
					"(∀x:A. x ∈ K ⇒ permutation_map(p, x) = x)",
				BySets(tower, operations, field.SubfieldOne.At(l, K)))
			q, automorphism := a.ObtainAs[Permutation[A]](
				"the finite subfield embedding is represented by an automorphism q of E fixing K",
				"∃q:permutation(A). "+
					"    q ∈ field_automorphisms(L, K, E) ∧ "+
					"    (∀x:A. x ∈ E ⇒ permutation_map(q, x) = permutation_map(p, x))",
				By(tower, maps, into, field_automorphism.FiniteSubfieldAutomorphism.Read(L).At(K, E, f)))
			qParts := a.Conjuncts(
				automorphism,
				"q is an automorphism of E over K",
				"q agrees with p on E")
			qSupported := a.Have(
				"q belongs to the symmetric group on E",
				"q ∈ symmetric_group(E)",
				BySets(qParts[0], field_automorphism.FieldAutomorphismsDef.At(l, K, E)))
			equal := a.Have(
				"q moves no point outside E and agrees with p on E, so it is the restriction of p",
				"permutation_restrict(E, p) = q",
				By(qSupported, qParts[1], symmetric_group.PermutationRestrictUnique.At(E, p, q)))
			a.Show(
				"the restriction is the automorphism q and agrees with p on E",
				equal.Rw(),
				By(qParts[0], qParts[1]))
		}),
})}

// RestrictionHomomorphism — restriction to a normal intermediate field
// is a homomorphism of the automorphism groups: the two sides agree on E
// because each automorphism carries E into E, and off E both are the
// identity.
var RestrictionHomomorphism = restrictionHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "RestrictionHomomorphism",
	Key:  "prop_3e0210fb6e8db0d2",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E M:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"subfield(L, M)",
			"K ⊆ E",
			"E ⊆ M",
			"finite_extension(L, K, E)",
			"normal_over(L, K, E)",
		},
		Conclusion: "group_homomorphism(galois_group(L, K, M), " +
			"    galois_group(L, K, E), " +
			"    λp:permutation(A). permutation_restrict(E, p))",
		Abbrev: Abbrev{{Name: "restriction", Text: "λp:permutation(A). permutation_restrict(E, p)"}},
	},
		func(a *Argument, L field.FieldFact[on.L], K, E, M *Expr[Set[A]], tower Fact) {
			l := a.TermAs[FieldOps[A]]("L")
			subgroup := a.Have(
				"the automorphisms of M over K form a subgroup of the permutation group",
				"subgroup(permutation_group, field_automorphisms(L, K, M))",
				By(tower, field_automorphism.AutomorphismsSubgroup.Read(L).At(K, M)))
			restricted := a.Have(
				"each restriction is an automorphism of E over K, "+
					"agreeing with the original on E and fixing its complement",
				Statement{
					Binders: "∀p:permutation(A).",
					Hypotheses: []string{
						"p ∈ field_automorphisms(L, K, M)",
					},
					Conclusion: "«restriction»(p) ∈ field_automorphisms(L, K, E) ∧ " +
						"(∀x:A. x ∈ E ⇒ permutation_map(«restriction»(p), x) = permutation_map(p, x)) ∧ " +
						"(∀x:A. x ∉ E ⇒ permutation_map(«restriction»(p), x) = x)",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[Permutation[A]]("p")
					inAut := b.Assume()
					maps := b.Have(
						"the restriction is an automorphism and agrees with p on E",
						"«restriction»(p) ∈ field_automorphisms(L, K, E) ∧ "+
							"(∀x:A. x ∈ E ⇒ permutation_map(«restriction»(p), x) = permutation_map(p, x))",
						By(tower, inAut, RestrictionAutomorphism.Read(L).At(K, E, M, p)))
					parts := b.Conjuncts(
						maps,
						"the restriction is an automorphism of E over K",
						"it agrees with p on E")
					outside := b.Have(
						"the restricted automorphism fixes the complement of E",
						"∀x:A. x ∉ E ⇒ permutation_map(«restriction»(p), x) = x",
						BySets(
							parts[0],
							field_automorphism.FieldAutomorphismsDef.At(l, K, E),
							symmetric_group.InSymmetricGroup.At(E, b.TermAs[Permutation[A]]("«restriction»(p)"))))
					b.Show(
						"the restriction acts as p on E and fixes its complement",
						By(parts[0], parts[1], outside))
				}))
			multiplicative := a.Have(
				"restriction respects composition",
				Statement{
					Binders: "∀p q:permutation(A).",
					Hypotheses: []string{
						"p ∈ field_automorphisms(L, K, M)",
						"q ∈ field_automorphisms(L, K, M)",
					},
					Conclusion: "«restriction»(p * q) = «restriction»(p) * «restriction»(q)",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[Permutation[A]]("p")
					q := b.FixAs[Permutation[A]]("q")
					inAut := b.Assume()
					pq := b.TermAs[Permutation[A]]("p * q")
					composite := b.Have(
						"the composite belongs to the same subgroup",
						"p * q ∈ field_automorphisms(L, K, M)",
						By(inAut, group.SubgroupMul.Read(subgroup).AsFact().At(p, q)))
					b.Do(Simp(Fwd(symmetric_group.PermutationEq), Fwd(symmetric_group.MapCompose)))
					x := b.FixAs[A]("x")
					b.Cases(b.TermAs[Bool]("x ∈ E"))
					b.When(
						"x lies in E",
						func(c *Argument, inE Fact) {
							into := c.Have(
								"q maps x back into E",
								"permutation_map(q, x) ∈ E",
								By(tower, inAut, inE, RestrictionInto.Read(L).At(K, E, M, q, x)))
							qValue := c.Have(
								"the restriction of q agrees with q at x",
								"permutation_map(«restriction»(q), x) = permutation_map(q, x)",
								By(inAut, inE, restricted.At(q)))
							pValue := c.Have(
								"the restriction of p agrees with p at q(x)",
								"permutation_map(«restriction»(p), permutation_map(q, x)) = "+
									"permutation_map(p, permutation_map(q, x))",
								By(inAut, into, restricted.At(p)))
							pqValue := c.Have(
								"the restriction of the composite agrees with it at x",
								"permutation_map(«restriction»(p * q), x) = permutation_map(p * q, x)",
								By(composite, inE, restricted.At(pq)))
							c.Show(
								"both composites apply q and then p",
								By(Normalized, qValue, pValue, pqValue, symmetric_group.MapCompose.At(p, q, x)))
						})
					b.Otherwise(
						"x lies outside E",
						func(c *Argument, outside Fact) {
							c.Show(
								"every restriction fixes x",
								By(inAut, composite, outside, restricted.At(p), restricted.At(q), restricted.At(pq)))
						})
				}))
			groups := a.Have(
				"both Galois groups are groups",
				"group_on(galois_group(L, K, M)) ∧ group_on(galois_group(L, K, E))",
				By(
					field_automorphism.GaloisGroupOn.Read(L).At(K, M),
					field_automorphism.GaloisGroupOn.Read(L).At(K, E)))
			a.Show(
				"restriction maps the source carrier into the target and preserves multiplication",
				Simp(
					Fwd(group_homomorphism.GroupHomomorphism),
					Fwd(field_automorphism.GaloisGroupDef),
					Fwd(group.RestrictGroupDef),
					Fwd(symmetric_group.PermutationGroupDef)),
				By(
					a.Simplified(
						groups,
						Fwd(field_automorphism.GaloisGroupDef),
						Fwd(group.RestrictGroupDef),
						Fwd(symmetric_group.PermutationGroupDef)),
					restricted,
					multiplicative))
		}),
})}

// RestrictionKernel — the automorphisms restricting to the identity on E
// are those fixing E, each inclusion read pointwise on E.
var RestrictionKernel = restrictionKernelThm{family.Add(registry.ProofEntry{
	Name: "RestrictionKernel",
	Key:  "prop_e8f69579cf1f641a",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E M:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"subfield(L, M)",
			"K ⊆ E",
			"E ⊆ M",
			"finite_extension(L, K, E)",
			"normal_over(L, K, E)",
		},
		Conclusion: "group_kernel(permutation_identity, " +
			"    field_automorphisms(L, K, M), " +
			"    λp:permutation(A). permutation_restrict(E, p)) = " +
			"field_automorphisms(L, E, M)",
	},
		func(a *Argument, L field.FieldFact[on.L], K, E, M *Expr[Set[A]], tower Fact) {
			ambient := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, K, M)")
			id := a.TermAs[Permutation[A]]("permutation_identity")
			f := a.TermAs[Fun[Permutation[A], Permutation[A]]]("λp:permutation(A). permutation_restrict(E, p)")
			a.Do(Simp(Fwd(set_basic.Extension.Inst[Permutation[A]]())))
			p := a.FixAs[Permutation[A]]("p")
			r := a.TermAs[Permutation[A]]("permutation_restrict(E, p)")
			a.Iff()
			a.Forward(
				"a permutation in the kernel fixes E",
				func(b *Argument, inKernel Fact) {
					kernel := b.Have(
						"p is an automorphism over K and its restriction is the identity",
						"p ∈ field_automorphisms(L, K, M) ∧ permutation_restrict(E, p) = permutation_identity",
						By(inKernel, group_homomorphism.InKernel.At(id, ambient, f, p)))
					fixes := b.Have(
						"each point of E is fixed by p because it is fixed by the restriction",
						"∀x:A. x ∈ E ⇒ permutation_map(p, x) = x",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							inE := c.Assume()
							c.Show(
								"the restriction agrees with p on E and moves no point",
								By(
									tower,
									kernel,
									inE,
									RestrictionAutomorphism.Read(L).At(K, E, M, p),
									symmetric_group.MapIdentity.At(x)))
						}))
					b.Show(
						"p preserves the field operations on M and fixes E",
						Simp(Fwd(field_automorphism.FieldAutomorphismsDef)),
						BySets(b.Simplified(kernel, Fwd(field_automorphism.FieldAutomorphismsDef)), fixes))
				})
			a.Backward(
				"an automorphism fixing E has trivial restriction",
				func(b *Argument, fixesE Fact) {
					inAut := b.Have(
						"p fixes K since K is contained in E",
						"p ∈ field_automorphisms(L, K, M)",
						BySets(tower, fixesE, field_automorphism.AutomorphismsAntitone.Read(L).At(K, E, M)))
					restricted := b.Have(
						"the restriction is an automorphism on E and agrees with p there",
						"permutation_restrict(E, p) ∈ field_automorphisms(L, K, E) ∧ "+
							"(∀x:A. x ∈ E ⇒ permutation_map(permutation_restrict(E, p), x) = permutation_map(p, x))",
						By(tower, inAut, RestrictionAutomorphism.Read(L).At(K, E, M, p)))
					supported := b.Have(
						"the restriction fixes points outside E",
						"∀x:A. x ∉ E ⇒ permutation_map(permutation_restrict(E, p), x) = x",
						BySets(
							b.Simplified(restricted, Fwd(field_automorphism.FieldAutomorphismsDef)),
							symmetric_group.InSymmetricGroup.At(E, r)))
					fixes := b.Have(
						"p fixes every point of E",
						"∀x:A. x ∈ E ⇒ permutation_map(p, x) = x",
						BySets(b.Simplified(fixesE, Fwd(field_automorphism.FieldAutomorphismsDef))))
					identity := b.Have(
						"the restriction is the identity on and off E",
						"permutation_restrict(E, p) = permutation_identity",
						Simp(Fwd(symmetric_group.PermutationEq), Fwd(symmetric_group.MapIdentity)),
						By(restricted, supported, fixes))
					b.Show(
						"p belongs to the kernel",
						By(inAut, identity, group_homomorphism.InKernel.At(id, ambient, f, p)))
				})
		}),
})}

// RestrictionOnto — every automorphism of a normal intermediate field
// fixing K is a restriction: by the first isomorphism theorem the image
// has as many members as the cosets of the kernel, that is the degree of E
// over K, and E has no more automorphisms over K than its degree.
var RestrictionOnto = restrictionOntoThm{family.Add(registry.ProofEntry{
	Name: "RestrictionOnto",
	Key:  "prop_d16fe592a605773",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E M:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"subfield(L, M)",
			"K ⊆ E",
			"E ⊆ M",
			"galois_over(L, K, M)",
			"normal_over(L, K, E)",
		},
		Conclusion: "image(λp:permutation(A). permutation_restrict(E, p), " +
			"    field_automorphisms(L, K, M)) = " +
			"field_automorphisms(L, K, E)",
		Abbrev: Abbrev{
			{Name: "restriction", Text: "λp:permutation(A). permutation_restrict(E, p)"},
			{Name: "image", Text: "image(«restriction», field_automorphisms(L, K, M))"},
			{Name: "cosets", Text: "left_cosets(permutation_compose, " +
				"    field_automorphisms(L, K, M), " +
				"    field_automorphisms(L, E, M))"},
			{Name: "quotient", Text: "quotient_group(galois_group(L, K, M), field_automorphisms(L, E, M))"},
			{Name: "imageGroup", Text: "restrict_group(galois_group(L, K, E), «image»)"},
		},
	},
		func(a *Argument, L field.FieldFact[on.L], K, E, M *Expr[Set[A]], tower Fact) {
			l := a.TermAs[FieldOps[A]]("L")
			autK := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, K, M)")
			autE := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, E, M)")
			target := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, K, E)")
			image := a.TermAs[Set[Permutation[A]]]("«image»")
			finite := a.Have(
				"M and E are finite over K",
				"finite_extension(L, K, M) ∧ finite_extension(L, K, E)",
				By(tower, GaloisOverDef.At(l, K, M), field_extension.TowerFinite.Read(L).At(K, E, M)))
			nested := a.Have(
				"K is contained in M",
				"K ⊆ M",
				BySets(tower))
			finiteCosets := a.Have(
				"the cosets of Aut_E(M) in Aut_K(M) form a finite set",
				"finite(«cosets»)",
				By(
					tower,
					nested,
					finite,
					field_automorphism.AutomorphismsBound.Read(L).At(K, M),
					quotient_group.LeftCosetsFinite.At(a.TermAs[Fun[Permutation[A], Fun[Permutation[A], Permutation[A]]]](
						"permutation_compose"), autK, autE)))
			restriction := a.Have(
				"restriction is a homomorphism of the Galois groups",
				"group_homomorphism(galois_group(L, K, M), galois_group(L, K, E), «restriction»)",
				By(tower, finite, RestrictionHomomorphism.Read(L).At(K, E, M)))
			kernel := a.Have(
				"its kernel consists of the automorphisms fixing E",
				"group_kernel(permutation_identity, field_automorphisms(L, K, M), «restriction») = "+
					"field_automorphisms(L, E, M)",
				By(tower, finite, RestrictionKernel.Read(L).At(K, E, M)))
			isomorphism := a.Have(
				"the quotient by the kernel is isomorphic to the image",
				"group_isomorphism(«quotient», «imageGroup», induced_map(«restriction»))",
				Simp(
					Fwd(field_automorphism.GaloisGroupDef),
					Fwd(group.RestrictGroupDef),
					Fwd(symmetric_group.PermutationGroupDef)),
				By(
					kernel,
					a.Simplified(
						quotient_group.FirstIsomorphism.Read(restriction),
						Fwd(field_automorphism.GaloisGroupDef),
						Fwd(group.RestrictGroupDef),
						Fwd(symmetric_group.PermutationGroupDef))))
			comparison := GroupPremises(isomorphism, group_isomorphism.IsomorphismFiniteCard.At(
				a.TermAs[group.GroupOps[Set[Permutation[A]]]]("«quotient»"),
				a.TermAs[group.GroupOps[Permutation[A]]]("«imageGroup»"),
				a.TermAs[Fun[Set[Permutation[A]], Permutation[A]]]("induced_map(«restriction»)")))
			count := a.Have(
				"the image has as many members as the cosets, namely the degree of E over K",
				"card(«image») = extension_degree(L, K, E)",
				By(tower, finiteCosets, comparison, CorrespondenceDegree.Read(L).At(K, E, M)))
			inTarget := a.Have(
				"the image is a subgroup of the target and lies in its carrier",
				"«image» ⊆ field_automorphisms(L, K, E)",
				By(
					group_homomorphism.ImageSubgroup.Read(restriction),
					group.SubgroupSubset,
					field_automorphism.GaloisGroupCarrier.At(l, K, E)))
			bound := a.Have(
				"the target is finite and has at most the degree of E over K members",
				"finite(field_automorphisms(L, K, E)) ∧ "+
					"card(field_automorphisms(L, K, E)) ≤ extension_degree(L, K, E)",
				By(tower, finite, field_automorphism.AutomorphismsBound.Read(L).At(K, E)))
			a.Show(
				"a subset at least as large as the finite target is the entire target",
				By(inTarget, bound, count, cardinality.CardSubsetLe.At(image, target)))
		}),
})}

// NormalIffNormalSubgroup — an intermediate field is normal over K
// exactly when the automorphisms fixing it form a normal subgroup. One way
// they are the kernel of restriction. The other way, conjugating by p⁻¹
// shows that p(x) is fixed by every automorphism fixing E, so every
// conjugate of a member x of E lies in E, and x's minimal polynomial, with
// as many roots in E as its degree, splits over E.
var NormalIffNormalSubgroup = normalIffNormalSubgroupThm{family.Add(registry.ProofEntry{
	Name: "NormalIffNormalSubgroup",
	Key:  "prop_3f5f0ab390836b9a",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E M:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"subfield(L, M)",
			"K ⊆ E",
			"E ⊆ M",
			"galois_over(L, K, M)",
		},
		Conclusion: "normal_over(L, K, E) ⇔ " +
			"normal_subgroup(galois_group(L, K, M), field_automorphisms(L, E, M))",
		Abbrev: Abbrev{
			{Name: "restriction", Text: "λp:permutation(A). permutation_restrict(E, p)"},
		},
	},
		func(a *Argument, L field.FieldFact[on.L], K, E, M *Expr[Set[A]], tower Fact) {
			l := a.TermAs[FieldOps[A]]("L")
			g := a.TermAs[group.GroupOps[Permutation[A]]]("galois_group(L, K, M)")
			autE := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, E, M)")
			a.Iff()
			a.Forward(
				"for a normal intermediate field the fixing group is the kernel of restriction",
				func(b *Argument, normal Fact) {
					finite := b.Have(
						"E is finite over K, lying inside the finite extension M",
						"finite_extension(L, K, E)",
						By(tower, GaloisOverDef.At(l, K, M), field_extension.TowerFinite.Read(L).At(K, E, M)))
					restriction := b.Have(
						"restriction is a group homomorphism",
						"group_homomorphism(galois_group(L, K, M), galois_group(L, K, E), «restriction»)",
						By(tower, normal, finite, RestrictionHomomorphism.Read(L).At(K, E, M)))
					kernel := b.Have(
						"its kernel is the group fixing E",
						"group_kernel(permutation_identity, field_automorphisms(L, K, M), «restriction») = "+
							"field_automorphisms(L, E, M)",
						By(tower, normal, finite, RestrictionKernel.Read(L).At(K, E, M)))
					b.Show(
						"the kernel of a homomorphism is normal",
						Simp(
							Fwd(field_automorphism.GaloisGroupDef),
							Fwd(group.RestrictGroupDef),
							Fwd(symmetric_group.PermutationGroupDef)),
						By(
							kernel,
							b.Simplified(
								group_homomorphism.KernelNormal.Read(restriction),
								Fwd(field_automorphism.GaloisGroupDef),
								Fwd(group.RestrictGroupDef),
								Fwd(symmetric_group.PermutationGroupDef))))
				})
			a.Backward(
				"normality of the fixing group keeps all conjugates in E",
				func(b *Argument, normal Fact) {
					galois := b.Have(
						"M is finite, normal and separable over K",
						"finite_extension(L, K, M) ∧ normal_over(L, K, M) ∧ (∀x:A. x ∈ M ⇒ separable_over(L, K, x))",
						By(tower, GaloisOverDef.At(l, K, M)))
					fixed := b.Have(
						"the fixed field of the subgroup is E",
						"fixed_field(M, field_automorphisms(L, E, M)) = E",
						By(tower, CorrespondenceFixed.Read(L).At(K, E, M)))
					groupK := b.Have(
						"the Galois group of M over K is a group",
						"group_on(galois_group(L, K, M))",
						Cite(field_automorphism.GaloisGroupOn.Read(L)))
					stable := b.Have(
						"every automorphism of M over K carries E into itself",
						"∀p:permutation(A). ∀x:A. p ∈ field_automorphisms(L, K, M) ∧ x ∈ E ⇒ permutation_map(p, x) ∈ E",
						Derive(func(c *Argument) {
							p := c.FixAs[Permutation[A]]("p")
							x := c.FixAs[A]("x")
							given := c.Assume()
							pinv := c.TermAs[Permutation[A]]("permutation_inverse(p)")
							inverse := c.Have(
								"the inverse belongs to the Galois group",
								"permutation_inverse(p) ∈ galois_group(L, K, M).carrier",
								Simp(
									Fwd(field_automorphism.GaloisGroupDef),
									Fwd(group.RestrictGroupDef),
									Fwd(symmetric_group.PermutationGroupDef)),
								By(given, group.InvIn.Read(groupK).AsFact().At(p)))
							inAut := c.Have(
								"p is an automorphism of M over K",
								"p ∈ field_automorphisms(L, K, M)",
								By(given))
							inM := c.Have(
								"p carries x into M",
								"permutation_map(p, x) ∈ M",
								BySets(tower, given, inAut, field_automorphism.AutomorphismMapsInto.At(l, K, M, p, x)))
							fixes := c.Have(
								"every automorphism fixing E also fixes p(x)",
								Statement{
									Binders: "∀q:permutation(A).",
									Hypotheses: []string{
										"q ∈ field_automorphisms(L, E, M)",
									},
									Conclusion: "permutation_map(q, permutation_map(p, x)) = permutation_map(p, x)",
								},
								Derive(func(d *Argument) {
									q := d.FixAs[Permutation[A]]("q")
									inSubgroup := d.Assume()
									conjugate := d.Have(
										"the conjugate by the inverse of p belongs to the normal subgroup",
										"permutation_inverse(p) * q * p ∈ field_automorphisms(L, E, M)",
										By(
											Normalized,
											inSubgroup,
											inverse,
											normal,
											group.NormalSubgroupConjugate.At(g, autE, pinv, q),
											group.InvInv.Read(symmetric_group.SymmetricGroup).At(p)))
									position := d.Have(
										"the conjugate fixes x since x lies in E",
										"permutation_map(permutation_inverse(p) * q * p, x) = x",
										BySets(given, d.Simplified(conjugate, Fwd(field_automorphism.FieldAutomorphismsDef))))
									d.Show(
										"applying p cancels its inverse in the conjugate",
										By(
											Normalized,
											d.Simplified(position, Fwd(symmetric_group.MapCompose)),
											symmetric_group.MapInverseRight.At(p, d.TermAs[A]("permutation_map(q, permutation_map(p, x))"))))
								}))
							inFixed := c.Have(
								"p(x) lies in the field fixed by the subgroup",
								"permutation_map(p, x) ∈ fixed_field(M, field_automorphisms(L, E, M))",
								Simp(Fwd(field_automorphism.FixedFieldDef)),
								BySets(inM, fixes))
							c.Show(
								"the fixed field is E",
								By(Normalized, fixed, inFixed))
						}))
					nested := b.Have(
						"K is contained in M",
						"K ⊆ M",
						BySets(tower))
					fieldE := b.Have(
						"E is a field under the inherited operations",
						"field_on(restrict_field(L, E))",
						By(tower, field.SubfieldFieldOn.Read(L).At(E)))
					minimalSplits := b.Have(
						"the minimal polynomial of each element of E algebraic over K splits over E",
						Statement{
							Binders: "∀x:A.",
							Hypotheses: []string{
								"x ∈ E",
								"algebraic_over(L, K, x)",
							},
							Conclusion: "polynomial_splits(restrict_ring(field_ring(L), E), minimal_polynomial(L, K, x))",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							given := c.Assume()
							m, minimal := c.LetAs[Fun[Nat, A]]("m", "minimal_polynomial(L, K, x)")
							_, rootSet := c.LetAs[Set[A]]("S", "polynomial_roots(M, m)")
							inM := c.Have(
								"x lies in M and is separable over K",
								"x ∈ M ∧ separable_over(L, K, x)",
								BySets(tower, given, galois))
							inL := c.Have(
								"x lies in L",
								"x ∈ L.carrier",
								BySets(tower, inM, field.SubfieldSubset.At(l, M)))
							size := c.Have(
								"the conjugates in M are as numerous as the degree of m",
								"has_size(S, polynomial_degree(m))",
								rootSet.Rw(),
								minimal.Rw(),
								By(tower, nested, galois, inM, ConjugatesCount.Read(L).AsFact().At(K, M, x)))
							inside := c.Have(
								"every root of m in M lies in E",
								"S ⊆ E",
								Derive(func(d *Argument) {
									d.Do(Simp(Fwd(set_basic.SubsetDef)))
									y := d.FixAs[A]("y")
									inS := d.Assume()
									root := d.Have(
										"y lies in M and is a root of m",
										"y ∈ M ∧ polynomial_eval(minimal_polynomial(L, K, x), y) = L.zero",
										BySets(inS, minimal, d.Simplified(rootSet, Fwd(polynomial_roots.PolynomialRootsDef))))
									p, image := d.UnpackAs[Permutation[A]](
										GroupPremises(tower, nested, galois, inM, root, ConjugateAutomorphism.Read(L).At(K, M, x, y)), "p")
									d.Show(
										"y is the image of x under an automorphism, which carries E into itself",
										By(Normalized, given, image, stable.At(p, x)))
								}))
							roots := c.Have(
								"S is also the root set of m in E",
								"polynomial_roots(E, m) = S",
								BySets(
									tower,
									inside,
									c.Simplified(rootSet, Fwd(polynomial_roots.PolynomialRootsDef)),
									polynomial_roots.PolynomialRootsDef))
							monic := c.Have(
								"m is monic with coefficients in E",
								"polynomial_monic(m) ∧ polynomial_over(E, m)",
								By(
									tower,
									given,
									inL,
									minimal,
									algebraic_element.MinimalPolynomialSpec.Read(L).AsFact().At(K, x),
									polynomial.PolynomialOverMono.At(c.TermAs[A]("L.zero"), K, E, m)))
							c.Show(
								"m is monic over E with as many roots in E as its degree, so it splits over E",
								Simp(Fwd(field.RestrictFieldRing)),
								By(
									Normalized,
									minimal,
									monic,
									roots,
									size,
									separable_polynomial.MonicRootsSplits.Read(fieldE).At(m)))
						}))
					b.Show(
						"all the indicated minimal polynomials split over E, so E is normal",
						By(tower, minimalSplits, NormalIffMinimalPolynomial.Read(L).At(K, E)))
				})
		}),
})}

// QuotientGalois — a normal intermediate field E is Galois over K, and the
// map restriction to E induces on cosets is an isomorphism from the quotient
// of Aut_K(M) by Aut_E(M) onto Aut_K(E): restriction is a homomorphism onto
// Aut_K(E) with kernel Aut_E(M), and the first isomorphism theorem applies.
var QuotientGalois = quotientGaloisThm{family.Add(registry.ProofEntry{
	Name: "QuotientGalois",
	Key:  "prop_2a3fac20866b6991",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E M:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"subfield(L, M)",
			"K ⊆ E",
			"E ⊆ M",
			"galois_over(L, K, M)",
			"normal_over(L, K, E)",
		},
		Conclusion: "galois_over(L, K, E) ∧ " +
			"group_isomorphism(«quotientAutomorphisms», galois_group(L, K, E), induced_map(«restriction»))",
		Abbrev: Abbrev{
			{Name: "quotientAutomorphisms", Text: "quotient_group(galois_group(L, K, M), " +
				"    field_automorphisms(L, E, M))"},
			{Name: "restriction", Text: "λp:permutation(A). permutation_restrict(E, p)"},
		},
	},
		func(a *Argument, L field.FieldFact[on.L], K, E, M *Expr[Set[A]], tower Fact) {
			galoisM := a.Have(
				"M is Galois over K",
				"galois_over(L, K, M)",
				By(tower))
			finiteNormalSeparable := a.Unfolded(galoisM, GaloisOverDef)
			finite := a.Have(
				"E lies inside the finite extension M, so it is finite over K",
				"finite_extension(L, K, E)",
				By(tower, finiteNormalSeparable, field_extension.TowerFinite.Read(L).At(K, E, M)))
			separable := a.Have(
				"each member of E is a member of M, so separable over K",
				"∀a:A. a ∈ E ⇒ separable_over(L, K, a)",
				By(tower, finiteNormalSeparable, set_basic.SubsetDef.At(E, M)))
			galoisE := a.Have(
				"E is Galois over K: finite, normal by hypothesis, and separable",
				"galois_over(L, K, E)",
				By(finite, tower, separable, GaloisOverDef))
			kernel := a.Have(
				"restriction to E has kernel Aut_E(M)",
				"group_kernel(permutation_identity, field_automorphisms(L, K, M), «restriction») = "+
					"field_automorphisms(L, E, M)",
				By(tower, finite, RestrictionKernel.Read(L).At(K, E, M)))
			image := a.Have(
				"and its image is all of Aut_K(E)",
				"image(«restriction», field_automorphisms(L, K, M)) = field_automorphisms(L, K, E)",
				By(tower, RestrictionOnto.Read(L).At(K, E, M)))
			restriction := a.Have(
				"restriction to E is a homomorphism of the automorphism groups",
				"group_homomorphism(galois_group(L, K, M), galois_group(L, K, E), «restriction»)",
				By(tower, finite, RestrictionHomomorphism.Read(L).At(K, E, M)))
			firstIsomorphism := a.Simplified(
				quotient_group.FirstIsomorphism.Read(restriction),
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(group.RestrictGroupDef))
			a.Show(
				"E is Galois over K, and the map restriction induces on the cosets of "+
					"its kernel is an isomorphism onto its image, which is all of Aut_K(E)",
				Simp(Fwd(field_automorphism.GaloisGroupDef), Fwd(group.RestrictGroupDef)),
				By(galoisE, firstIsomorphism, kernel, image))
		}),
})}
