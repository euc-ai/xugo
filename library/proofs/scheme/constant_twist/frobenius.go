// frobenius.go — the Frobenius of the composite N of L with the field l of
// card(k)^e constants: an automorphism of N over L raising each constant of l
// to its card(k)-th power. One exists; it has order e, its powers are the
// Galois group of N over L, and it fixes exactly L; and its r-th power on the
// composite with the field of card(k)^(r·d) constants fixes exactly the
// composite with the field of card(k)^r constants.

package constant_twist

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_galois"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantFrobeniusExists — the composite of L with the field l of
// card(k)^e constants, e > 0, has an automorphism over L raising each
// constant of l to its card(k)-th power: that power is an automorphism of l
// over k (finite_field.FrobeniusConstantAutomorphism), and it extends over L
// (ConstantAutomorphismExtends).
var ConstantFrobeniusExists = constantFrobeniusExistsThm{family.Add(registry.ProofEntry{
	Name: "ConstantFrobeniusExists",
	Key:  "prop_1e679e0af749948b",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "constants", Text: "finite_constants(field_ring(M), card(k), e)"},
			{Name: "composite", Text: "constant_composite(M, L, «constants»)"},
		},
		Binders: "∀M:field_on(A). ∀k L:set(A). ∀e:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, L)",
			"finite(k)",
			"0 < e",
		},
		Conclusion: "∃p:permutation(A). " +
			"    p ∈ field_automorphisms(M, L, «composite») ∧ " +
			"    (∀c:A. c ∈ «constants» ⇒ permutation_map(p, c) = monoid_pow(M.mul, M.one, c, card(k)))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, L *Expr[Set[A]],
		e *Expr[Nat],
		closed, regular, finiteK, positive Fact,
	) {
		constants := a.TermAs[Set[A]]("«constants»")
		data := readConstantComposite(a, M, L, k, e, closed, regular, finiteK, positive)
		v, power := a.ObtainAs[Permutation[A]](
			"the card(k)-th power is an automorphism v of the constants over k",
			"∃v:permutation(A). "+
				"    v ∈ field_automorphisms(M, k, «constants») ∧ "+
				"    (∀c:A. c ∈ «constants» ⇒ permutation_map(v, c) = monoid_pow(M.mul, M.one, c, card(k)))",
			By(
				data.subK,
				finiteK,
				data.subC,
				data.kInC,
				data.finiteC,
				finite_field.FrobeniusConstantAutomorphism.Read(M).At(k, constants)))
		_, extends := a.ObtainAs[Permutation[A]](
			"v extends over L",
			"∃u:permutation(A). "+
				"    u ∈ field_automorphisms(M, L, «composite») ∧ "+
				"    (∀c:A. c ∈ «constants» ⇒ permutation_map(u, c) = permutation_map(v, c))",
			By(closed, regular, finiteK, positive, power, ConstantAutomorphismExtends.Read(M).At(k, L, e, v)))
		a.Show(
			"the extension raises the constants to the card(k)-th power",
			By(extends, power))
	}),
})}

// ConstantFrobeniusGenerator — a Frobenius p of the composite N of L with
// the field l of card(k)^e constants has order exactly e, and its powers are
// the Galois group of N over L. N is Galois over L of degree [l : k] = e, so
// the group has e members; p acts as the identity on L and as the card(k)-th
// power on l, so its order is e (ConstantTwistOrder at the identity of L); and
// its powers below e fill a group of e members holding it
// (symmetric_group.PowersFillSubgroup).
var ConstantFrobeniusGenerator = constantFrobeniusGeneratorThm{family.Add(registry.ProofEntry{
	Name: "ConstantFrobeniusGenerator",
	Key:  "prop_8061da85b1c619fe",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "constants", Text: "finite_constants(field_ring(M), card(k), e)"},
			{Name: "composite", Text: "constant_composite(M, L, «constants»)"},
			{Name: "powers", Text: "{permutation_pow(p, j) | j:num | j < e}"},
			{Name: "autos", Text: "field_automorphisms(M, L, «composite»)"},
		},
		Binders: "∀M:field_on(A). ∀k L:set(A). ∀e:num. ∀p:permutation(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, L)",
			"finite(k)",
			"0 < e",
			"p ∈ «autos»",
			"∀c:A. c ∈ «constants» ⇒ permutation_map(p, c) = monoid_pow(M.mul, M.one, c, card(k))",
		},
		Conclusion: "permutation_pow(p, e) = permutation_identity ∧ " +
			"permutation_order(p) = e ∧ " +
			"«powers» = «autos»",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, L *Expr[Set[A]],
		e *Expr[Nat],
		p *Expr[Permutation[A]],
		closed, regular, finiteK, positive, member, action Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		E := a.TermAs[Set[A]]("«constants»")
		C := a.TermAs[Set[A]]("«composite»")
		id := a.TermAs[Permutation[A]]("permutation_identity")
		G := a.TermAs[group.GroupOps[Permutation[A]]]("permutation_group")
		auts := a.TermAs[Set[Permutation[A]]]("«autos»")
		data := readConstantComposite(a, M, L, k, e, closed, regular, finiteK, positive)
		perfect := a.Have(
			"the constant field is perfect",
			"perfect_field(restrict_field(M, k))",
			By(a.Unfolded(regular, function_field.RegularFunctionFieldDef)))
		deg := a.Have(
			"the degree upstairs equals the degree of the constants",
			"finite_extension(M, L, «composite») ∧ "+
				"extension_degree(M, L, «composite») = extension_degree(M, k, «constants»)",
			Simp(Fwd(constant_composite.ConstantCompositeDef)),
			By(
				data.subK,
				data.subL,
				data.subC,
				data.kInL,
				data.kInC,
				data.finiteC,
				perfect,
				data.exact,
				constant_composite.ConstantExtensionDegree.Read(M).At(k, L, E)))
		galois := a.Have(
			"the composite is Galois over L",
			"galois_over(M, L, «composite»)",
			By(closed, regular, finiteK, positive, constant_galois.ConstantCompositeGalois.Read(M).At(L, k, e)))
		levelDegree := a.Have(
			"the constants have degree e over k",
			"extension_degree(M, k, «constants») = e",
			By(
				closed,
				data.subK,
				finiteK,
				positive,
				finite_field.FiniteConstantsAutomorphisms.Read(M).At(k, e)))
		count := a.Have(
			"a Galois extension has as many automorphisms as its degree",
			"finite(«autos») ∧ card(«autos») = extension_degree(M, L, «composite»)",
			By(
				data.subL,
				data.subN,
				data.LInN,
				deg,
				galois,
				galois_correspondence.GaloisIffCard.Read(M).At(L, C),
				field_automorphism.AutomorphismsBound.Read(M).At(L, C)))
		size := a.Have(
			"so the Galois group has e members",
			"has_size(«autos», e)",
			By(deg, levelDegree, count, cardinality.HasSizeDef))
		baseAut := a.Have(
			"the identity is an automorphism of L over L",
			"permutation_identity ∈ field_automorphisms(M, L, L)",
			By(
				M,
				field_automorphism.AutomorphismsSubgroup.Read(M).At(L, L),
				group.SubgroupOne.At(G, a.TermAs[Set[Permutation[A]]]("field_automorphisms(M, L, L)")),
				symmetric_group.PermutationGroupDef))
		fixes := a.Have(
			"p acts as the identity on the base",
			"∀x:A. x ∈ L ⇒ permutation_map(p, x) = permutation_map(permutation_identity, x)",
			BySets(member, field_automorphism.FieldAutomorphismsDef.At(m, L, C), symmetric_group.MapIdentity))
		order := a.Have(
			"the lift of Frobenius has order e",
			"permutation_pow(p, e) = permutation_identity ∧ permutation_order(p) = e",
			By(
				closed,
				regular,
				finiteK,
				positive,
				baseAut,
				symmetric_group.PermutationPowerOfIdentity.Inst[A]().At(e),
				member,
				fixes,
				action,
				ConstantTwistOrder.Read(M).At(L, k, L, e, id, p)))
		all := a.Have(
			"the powers of p below its order fill the Galois group, a group of e automorphisms holding p",
			"«powers» = «autos»",
			By(
				positive,
				order,
				size,
				member,
				field_automorphism.AutomorphismsSubgroup.Read(M).At(L, C),
				symmetric_group.PowersFillSubgroup.At(auts, p, e)))
		a.Show(
			"Frobenius generates the full group with exact order e",
			By(order, all))
	}),
})}

// ConstantFrobeniusFixedField — a Frobenius p of the composite of L with the
// field of card(k)^e constants fixes exactly L: its powers are the Galois
// group (ConstantFrobeniusGenerator), so it fixes what the group fixes
// (field_automorphism.FixedFieldOfGenerator), and the composite is Galois
// over L (constant_galois.ConstantCompositeGalois).
var ConstantFrobeniusFixedField = constantFrobeniusFixedFieldThm{family.Add(registry.ProofEntry{
	Name: "ConstantFrobeniusFixedField",
	Key:  "prop_df4b9c0751507ccd",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "constants", Text: "finite_constants(field_ring(M), card(k), e)"},
			{Name: "composite", Text: "constant_composite(M, L, «constants»)"},
			{Name: "autos", Text: "field_automorphisms(M, L, «composite»)"},
		},
		Binders: "∀M:field_on(A). ∀k L:set(A). ∀e:num. ∀p:permutation(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, L)",
			"finite(k)",
			"0 < e",
			"p ∈ «autos»",
			"∀c:A. c ∈ «constants» ⇒ permutation_map(p, c) = monoid_pow(M.mul, M.one, c, card(k))",
		},
		Conclusion: "fixed_field(«composite», {p}) = L",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, L *Expr[Set[A]],
		e *Expr[Nat],
		p *Expr[Permutation[A]],
		closed, regular, finiteK, positive, member, action Fact,
	) {
		C := a.TermAs[Set[A]]("«composite»")
		auts := a.TermAs[Set[Permutation[A]]]("«autos»")
		data := readConstantComposite(a, M, L, k, e, closed, regular, finiteK, positive)
		powers := a.Have(
			"every member of the Galois group is a power of p",
			"∀h:permutation(A). h ∈ «autos» ⇒ ∃j:num. h = permutation_pow(p, j)",
			BySets(
				closed,
				regular,
				finiteK,
				positive,
				member,
				action,
				ConstantFrobeniusGenerator.Read(M).At(k, L, e, p)))
		same := a.Have(
			"so p fixes what the Galois group fixes",
			"fixed_field(«composite», {p}) = fixed_field(«composite», «autos»)",
			By(member, powers, field_automorphism.FixedFieldOfGenerator.At(C, p, auts)))
		galois := a.Have(
			"the composite is Galois over L",
			"galois_over(M, L, «composite»)",
			By(closed, regular, finiteK, positive, constant_galois.ConstantCompositeGalois.Read(M).At(L, k, e)))
		a.Show(
			"and the Galois group fixes exactly L",
			same.Rw(),
			By(
				data.subL,
				data.subN,
				data.LInN,
				galois,
				a.Unfolded(galois, galois_correspondence.GaloisOverDef),
				galois_correspondence.GaloisIffFixed.Read(M).At(L, C)))
	}),
})}

// ConstantFrobeniusPowerFixedField — the r-th power of a Frobenius p of the
// level r·d fixes exactly the level r. It fixes L and the constants of the
// level r, which have card(k)^r members (finite_field.FiniteConstantsSubfield),
// so it fixes the level r, and it acts on the constants of the level r·d as
// the card(k)^r-th power (finite_field.FrobeniusPermutationPower). The level
// r·d is the composite of the level r with those constants
// (constant_composite.ConstantCompositeAbsorb), and the level r is regular
// over its constants (constant_composite.RegularConstantExtension), so p^r is
// a Frobenius of that extension of degree d, whose fixed field is the level r
// (ConstantFrobeniusFixedField).
var ConstantFrobeniusPowerFixedField = constantFrobeniusPowerFixedFieldThm{family.Add(registry.ProofEntry{
	Name: "ConstantFrobeniusPowerFixedField",
	Key:  "prop_9030481563b1f9b9",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "constants", Text: "λj:num. finite_constants(field_ring(M), card(k), j)"},
			{Name: "level", Text: "λj:num. constant_composite(M, L, «constants»(j))"},
			{Name: "fixed", Text: "fixed_field(«level»(r*d), {permutation_pow(p, r)})"},
		},
		Binders: "∀M:field_on(A). ∀k L:set(A). ∀r d:num. ∀p:permutation(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, L)",
			"finite(k)",
			"0 < r",
			"0 < d",
			"p ∈ field_automorphisms(M, L, «level»(r*d))",
			"∀c:A. c ∈ «constants»(r*d) ⇒ permutation_map(p, c) = monoid_pow(M.mul, M.one, c, card(k))",
		},
		Conclusion: "«fixed» = «level»(r)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, L *Expr[Set[A]],
		r, d *Expr[Nat],
		p *Expr[Permutation[A]],
		closed, regular, finiteK, positiveR, positiveD, member, acts Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[comm_ring.RingOps[A]]("field_ring(M)")
		ringM := field.RingOn.Read(M)
		q := a.TermAs[Nat]("card(k)")
		rd := a.TermAs[Nat]("r*d")
		constantsR, constantsRD := a.TermAs[Set[A]]("«constants»(r)"), a.TermAs[Set[A]]("«constants»(r*d)")
		levelR, levelRD := a.TermAs[Set[A]]("«level»(r)"), a.TermAs[Set[A]]("«level»(r*d)")
		power := a.TermAs[Permutation[A]]("permutation_pow(p, r)")
		powerSet := a.TermAs[Set[Permutation[A]]]("{permutation_pow(p, r)}")
		fixedByPower := a.TermAs[Set[A]]("«fixed»")
		automorphisms := a.TermAs[Set[Permutation[A]]]("field_automorphisms(M, L, «level»(r*d))")
		positiveRD := a.Have(
			"the upper level is positive",
			"0 < r*d",
			ByArith(positiveR, positiveD))
		lower := readConstantComposite(a, M, L, k, r, closed, regular, finiteK, positiveR)
		upper := readConstantComposite(a, M, L, k, rd, closed, regular, finiteK, positiveRD)
		size := a.Have(
			"the constants of the level r have card(k)^r members",
			"finite(«constants»(r)) ∧ card(«constants»(r)) = card(k)^r",
			By(
				closed,
				lower.subK,
				finiteK,
				positiveR,
				finite_field.FiniteConstantsSubfield.Read(M).At(k, r),
				cardinality.HasSizeDef))
		relativeConstants := a.Have(
			"extending them by d gives the constants of the level r·d",
			"finite_constants(field_ring(M), card(«constants»(r)), d) = «constants»(r*d)",
			By(size, finite_field.FiniteConstantsTower.At(ring, q, r, d)))
		included := a.Have(
			"the constants of the level r lie among those of the level r·d",
			"«constants»(r) ⊆ «constants»(r*d)",
			By(
				ringM,
				nat_divides.DividesOwnMultiple.At(r, d),
				finite_field.FiniteConstantsMono.Read(ringM).At(q, r, rd)))
		relativeComposite := a.Have(
			"the level r·d is the composite of the level r with those constants",
			"constant_composite(M, «level»(r), «constants»(r*d)) = «level»(r*d)",
			By(
				lower.subL,
				lower.subC,
				upper.subC,
				included,
				constant_composite.ConstantCompositeAbsorb.Read(M).At(L, constantsR, constantsRD)))
		regularLower := a.Have(
			"the level r is regular over its constants",
			"regular_function_field(M, «constants»(r), «level»(r))",
			By(
				regular,
				lower.subC,
				lower.kInC,
				lower.finiteC,
				constant_composite.RegularConstantExtension.Read(M).At(k, L, constantsR)))
		automorphism := a.Have(
			"p^r is an automorphism of the level r·d over L",
			"permutation_pow(p, r) ∈ field_automorphisms(M, L, «level»(r*d))",
			By(
				member,
				field_automorphism.AutomorphismsSubgroup.Read(M).At(L, levelRD),
				symmetric_group.PermutationPowerIn.At(automorphisms, p, r)))
		onConstants := a.Have(
			"p^r raises the constants of the level r·d to the card(k)^r-th power",
			Statement{
				Binders: "∀x:A.",
				Hypotheses: []string{
					"x ∈ «constants»(r * d)",
				},
				Conclusion: "permutation_map(permutation_pow(p, r), x) = " +
					"monoid_pow(M.mul, M.one, x, card(«constants»(r)))",
			},
			a.ForEach(func(x *Expr[A]) Action {
				return By(
					M,
					size,
					upper.subC,
					acts,
					field.SubfieldSubset.At(m, constantsRD),
					At(field.SubfieldPowerIn, m, constantsRD),
					At(finite_field.FrobeniusPermutationPower, m, constantsRD, p, q, r, x))
			}))
		fixesConstants := a.Have(
			"so it fixes the constants of the level r",
			"∀x:A. x ∈ «constants»(r) ⇒ permutation_map(permutation_pow(p, r), x) = x",
			BySets(included, size, onConstants, finite_field.FiniteConstantsDef.At(ring, q, r)))
		fixesL := a.Have(
			"it fixes L",
			"∀x:A. x ∈ L ⇒ permutation_map(permutation_pow(p, r), x) = x",
			BySets(automorphism, field_automorphism.FieldAutomorphismsDef.At(m, L, levelRD)))
		subfield := a.Have(
			"the points it fixes form a subfield",
			"subfield(M, «fixed»)",
			BySets(
				upper.subN,
				automorphism,
				field_automorphism.FixedFieldSubfield.Read(M).At(L, levelRD, powerSet)))
		generators := a.Have(
			"which holds L and the constants of the level r",
			"L ⊆ «fixed» ∧ «constants»(r) ⊆ «fixed»",
			Simp(Fwd(field_automorphism.FixedFieldDef)),
			BySets(fixesConstants, fixesL, included, upper.LInN, upper.cInN))
		fixesLower := a.Have(
			"so the level r, the field these generate",
			"«level»(r) ⊆ «fixed»",
			By(
				subfield,
				generators,
				constant_composite.ConstantCompositeDef.At(m, L, constantsR),
				algebraic_element.AdjoinLeast.Read(M).At(L, constantsR, fixedByPower)))
		pointwise := a.Have(
			"p^r fixes each point of the level r",
			"∀x:A. x ∈ «level»(r) ⇒ permutation_map(permutation_pow(p, r), x) = x",
			BySets(fixesLower, field_automorphism.FixedFieldDef.At(levelRD, powerSet)))
		overLower := a.Have(
			"so it is an automorphism of the level r·d over the level r",
			"permutation_pow(p, r) ∈ field_automorphisms(M, «level»(r), «level»(r*d))",
			Simp(Fwd(field_automorphism.FieldAutomorphismsDef)),
			BySets(a.Unfolded(automorphism, field_automorphism.FieldAutomorphismsDef), pointwise))
		relativeAutomorphism := a.Have(
			"read over the level r, the level r·d is its constant extension of degree d",
			"permutation_pow(p, r) ∈ "+
				"field_automorphisms(M, "+
				"    «level»(r), "+
				"    constant_composite(M, «level»(r), finite_constants(field_ring(M), card(«constants»(r)), d)))",
			relativeConstants.Rw(),
			relativeComposite.Rw(),
			By(overLower))
		relativeAction := a.Have(
			"raising those constants to the card(k)^r-th power",
			Statement{
				Binders: "∀x:A.",
				Hypotheses: []string{
					"x ∈ finite_constants(field_ring(M), card(«constants»(r)), d)",
				},
				Conclusion: "permutation_map(permutation_pow(p, r), x) = " +
					"monoid_pow(M.mul, M.one, x, card(«constants»(r)))",
			},
			relativeConstants.Rw(),
			By(onConstants))
		overLevelR := a.Have(
			"so p^r is a Frobenius of that extension, which fixes exactly the level r",
			"fixed_field(constant_composite(M, "+
				"        «level»(r), "+
				"        finite_constants(field_ring(M), card(«constants»(r)), d)), "+
				"    {permutation_pow(p, r)}) = "+
				"«level»(r)",
			By(
				M,
				closed,
				regularLower,
				size,
				positiveD,
				relativeAutomorphism,
				relativeAction,
				At(ConstantFrobeniusFixedField, m, constantsR, levelR, d, power)))
		a.Show(
			"read at the level r·d",
			By(a.Simplified(overLevelR, Fwd(relativeConstants), Fwd(relativeComposite))))
	}),
})}
