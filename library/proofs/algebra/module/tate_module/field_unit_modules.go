// field_unit_modules.go — an automorphism of a subfield carries a group of its
// nonzero members onto its image isomorphically, as modules over the
// integers.

package tate_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldAutomorphismUnitsIsomorphism — an automorphism q of a subfield S of a
// field L carries a set X of nonzero members of S onto its image Y, and when
// both are groups under the product, read as modules over the integers, it is
// an isomorphism of those modules: q is an automorphism of the multiplicative
// group of S, so integer-linear (GroupIntegerModuleHom), one-to-one, and onto
// Y.
var FieldAutomorphismUnitsIsomorphism = fieldAutomorphismUnitsIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "FieldAutomorphismUnitsIsomorphism",
	Key:  "prop_72b0d6544ac6daaf",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀q:permutation(A). ∀X Y:set(A).",
		Hypotheses: []string{
			"subfield(L, S)",
			"q ∈ field_automorphisms(L, ∅, S)",
			"X ⊆ S ∖ {L.zero}",
			"image(permutation_map(q), X) = Y",
			"module_on(int_ring, «unitGroup»(X))",
			"module_on(int_ring, «unitGroup»(Y))",
		},
		Conclusion: "module_isomorphism(int_ring, «unitGroup»(X), «unitGroup»(Y), permutation_map(q))",
		Abbrev: Abbrev{
			// A set of nonzero members of S as a group under the product, read as a module over the integers.
			{Name: "unitGroup", Text: "λX:set(A). " +
				"    group_integer_module(restrict_group(field_units(restrict_field(L, S)), X))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S *Expr[Set[A]],
		q *Expr[symmetric_group.Permutation[A]],
		X, Y *Expr[Set[A]],
		sub, automorphism, inside, onto, moduleX, moduleY Fact,
	) {
		units := a.TermAs[group.GroupOps[A]]("field_units(restrict_field(L, S))")
		qMap := a.TermAs[Fun[A, A]]("permutation_map(q)")
		fieldS := a.Have(
			"S is a field",
			"field_on(restrict_field(L, S))",
			By(sub, field.SubfieldFieldOn.Read(L).At(S)))
		fixes := a.Have(
			"q fixes zero and one",
			"permutation_map(q, L.zero) = L.zero ∧ permutation_map(q, L.one) = L.one",
			By(
				sub,
				automorphism,
				field_automorphism.AutomorphismFixesUnits.Read(L).At(a.TermAs[Set[A]]("∅"), S, q)))
		nonzero := a.Have(
			"q maps nonzero members of S to nonzero members of S",
			"∀x:A. x ∈ S ∖ {L.zero} ⇒ permutation_map(q, x) ∈ S ∖ {L.zero}",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				given := b.Assume()
				member := b.Have(
					"x is a nonzero member of S",
					"x ∈ S ∧ x ≠ L.zero",
					BySets(given))
				image := b.Have(
					"q maps S into S",
					"permutation_map(q, x) ∈ S",
					By(
						member,
						automorphism,
						field_automorphism.AutomorphismMapsInto.At(
							a.TermAs[FieldOps[A]]("L"), b.TermAs[Set[A]]("∅"), S, q, x)))
				b.Show(
					"and is one-to-one, fixing zero",
					By(
						member,
						image,
						fixes,
						set_basic.InUniv,
						symmetric_group.MapBijective.At(q),
						functions.InjectiveOnDef.At(b.TermAs[Set[A]]("𝕌"), b.TermAs[Fun[A, A]]("permutation_map(q)")),
						set_basic.InDiff,
						set_basic.InSing))
			}))
		groupS := a.Have(
			"the nonzero members of S form a group under the product",
			"group_on(field_units(restrict_field(L, S)))",
			By(field.FieldUnitsAbelianGroupOn.Read(fieldS), abelian_group.GroupOn.At(units)))
		laws := a.Simplified(automorphism, Fwd(field_automorphism.FieldAutomorphismsDef))
		products := a.Have(
			"q keeps products of members of S",
			"∀x y:A. x ∈ S ∧ y ∈ S ⇒ permutation_map(q, x * y) = permutation_map(q, x) * permutation_map(q, y)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.FixAs[A]("y")
				inS := b.Assume()
				b.Show(
					"q is multiplicative on S",
					By(inS, laws))
			}))
		multiplicative := a.Have(
			"q is an endomorphism of the multiplicative group of S",
			"group_homomorphism(field_units(restrict_field(L, S)), "+
				"    field_units(restrict_field(L, S)), "+
				"    permutation_map(q))",
			By(
				groupS,
				nonzero,
				products,
				field.FieldUnitsDef,
				field.RestrictFieldDef,
				set_basic.InDiff,
				group_homomorphism.GroupHomomorphism.At(units, units, qMap)))
		linear := a.Have(
			"so it is integer-linear on the units of S",
			"module_homomorphism(int_ring, "+
				"    group_integer_module(field_units(restrict_field(L, S))), "+
				"    group_integer_module(field_units(restrict_field(L, S))), "+
				"    permutation_map(q))",
			By(
				multiplicative,
				field.FieldUnitsAbelianGroupOn.Read(fieldS),
				GroupIntegerModuleHom.At(units, units, qMap)))
		into := a.Have(
			"q maps X into Y",
			"∀u:A. u ∈ X ⇒ permutation_map(q, u) ∈ Y",
			Derive(func(b *Argument) {
				b.FixAs[A]("u")
				inX := b.Assume()
				b.Show(
					"Y is the image of X",
					By(inX, onto, set_basic.InImage))
			}))
		nonzeroX := a.Have(
			"the members of X are nonzero members of S",
			"∀u:A. u ∈ X ⇒ u ∈ S ∧ u ≠ L.zero",
			BySets(inside))
		sums := a.Have(
			"q keeps products of members of X",
			"∀u v:A. u ∈ X ∧ v ∈ X ⇒ permutation_map(q, u * v) = permutation_map(q, u) * permutation_map(q, v)",
			Derive(func(b *Argument) {
				u, v := b.FixAs[A]("u"), b.FixAs[A]("v")
				inX := b.Assume()
				b.Show(
					"they lie in S",
					By(inX, nonzeroX.At(u), nonzeroX.At(v), products.At(u, v)))
			}))
		powers := a.Have(
			"q keeps integer powers of members of X",
			Statement{
				Binders:    "∀c:int. ∀u:A.",
				Hypotheses: []string{"u ∈ X"},
				Conclusion: "permutation_map(q, «unitGroup»(X).smul(c, u)) = " +
					"«unitGroup»(Y).smul(c, permutation_map(q, u))",
			},
			Derive(func(b *Argument) {
				c, u := b.FixAs[Int]("c"), b.FixAs[A]("u")
				inX := b.Assume()
				b.Show(
					"an integer power in X is the integer power among the units of S",
					By(
						inX,
						nonzeroX.At(u),
						set_basic.InUniv.At(c),
						field.FieldUnitsDef,
						field.RestrictFieldDef,
						set_basic.InDiff,
						set_basic.InSing,
						module_homomorphism.HomSmul.Read(linear).AsFact().At(c, u),
						GroupIntegerModuleDef,
						group.RestrictGroupDef))
			}))
		restricted := a.Have(
			"and on X, with values in Y",
			"module_homomorphism(int_ring, «unitGroup»(X), «unitGroup»(Y), permutation_map(q))",
			By(
				moduleX,
				moduleY,
				into,
				sums,
				powers,
				GroupIntegerModuleDef,
				group.RestrictGroupDef,
				field.FieldUnitsDef,
				field.RestrictFieldDef,
				module_homomorphism.ModuleHomomorphismDef.At(
					a.TermAs[module_record.RingOps[Int]]("int_ring"),
					a.TermAs[module_record.ModuleOps[Int, A]]("«unitGroup»(X)"),
					a.TermAs[module_record.ModuleOps[Int, A]]("«unitGroup»(Y)"),
					qMap)))
		oneToOne := a.Have(
			"q is one-to-one on X",
			"injective_on(X, permutation_map(q))",
			By(
				symmetric_group.MapBijective.At(q),
				set_order.SubsetUniv.At(X),
				functions.InjectiveOnSubset.At(qMap, X, a.TermAs[Set[A]]("𝕌"))))
		a.Show(
			"so an isomorphism of X onto Y",
			By(
				restricted,
				oneToOne,
				onto,
				GroupIntegerModuleDef,
				group.RestrictGroupDef,
				module_homomorphism.ModuleIsomorphismDef.At(
					a.TermAs[module_record.RingOps[Int]]("int_ring"),
					a.TermAs[module_record.ModuleOps[Int, A]]("«unitGroup»(X)"),
					a.TermAs[module_record.ModuleOps[Int, A]]("«unitGroup»(Y)"),
					qMap)))
	}),
})}
