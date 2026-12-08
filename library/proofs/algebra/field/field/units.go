// units.go — the multiplicative group of a field: its nonzero elements
// under its product, identity and inverse, which form an abelian group.

package field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldUnitsDef — the multiplicative group of a field: its nonzero
// elements under its product, identity and inverse.
var FieldUnitsDef = fieldUnitsDefThm{family.Define(registry.DefEntry{
	Name:  "FieldUnitsDef",
	Key:   "prop_8b0f674fd8214582",
	Const: "field_units",
	Type:  "field_ops(A) → group_ops(A)",
	Equations: []string{
		"∀F:field_ops(A). field_units(F) = mk_group(F.mul, F.one, F.inv, F.carrier ∖ {F.zero})",
	},
	Deps: []registry.EntryLike{
		FieldOpsData.Fields[1],
		FieldOpsData.Fields[3],
		FieldOpsData.Fields[4],
		FieldOpsData.Fields[6],
		FieldOpsData.Fields[8],
	},
})}

// FieldUnitsAbelianGroupOn — the nonzero elements of a field form an abelian
// group under its product: one is nonzero, a product of nonzero elements is
// nonzero (a field has no zero divisors), the inverse of a nonzero element is
// a nonzero element, and associativity, the identity, the left inverse and
// commutativity are the field's laws.
var FieldUnitsAbelianGroupOn = fieldUnitsAbelianGroupOnThm{family.Add(registry.ProofEntry{
	Name: "FieldUnitsAbelianGroupOn",
	Key:  "prop_37dd3f7d2b0c4108",
	Build: family.Theorem("∀F:field_on(A). abelian_group_on(field_units(F))",
		func(a *Argument, F FieldFact[on.F]) {
			ring := RingOn.Read(F)
			monoid := comm_ring.MulMonoidOn.Read(ring)
			nonzero := a.Have(
				"a nonzero element is an element of the field other than zero",
				"∀x:A. x ∈ F.carrier ∖ {F.zero} ⇔ x ∈ F.carrier ∧ x ≠ F.zero",
				BySets())
			a.Show(
				"the nonzero elements satisfy each axiom of an abelian group under the field's operations",
				Unfold(abelian_group.AbelianGroupOn),
				Unfold(group.GroupOn),
				SplitConjAll(
					Case(
						"one is not zero",
						By(nonzero.At(a.TermAs[A]("F.one")), comm_ring.OneIn.Read(ring), OneNotZeroOn.Read(F))),
					Case(
						"a product of nonzero elements is nonzero, a field having no zero divisors",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							both := b.Assume()
							b.Show(
								"x · y lies in the field, and it is zero only when x or y is",
								By(
									nonzero.At(x),
									nonzero.At(y),
									nonzero.At(b.TermAs[A]("x * y")),
									both,
									comm_ring.MulIn.Read(ring).AsFact().At(x, y),
									MulEqZeroOn.Read(F).AsFact().At(x, y)))
						})),
					Case(
						"the inverse of a nonzero element is a nonzero element",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							member := b.Assume()
							b.Show(
								"the inverse lies in the field, and it is zero only when x is",
								By(
									nonzero.At(x),
									nonzero.At(b.TermAs[A]("F.inv(x)")),
									member,
									InvIn.Read(F).AsFact().At(x),
									InvEqZeroOn.Read(F).AsFact().At(x)))
						})),
					Case(
						"the product associates",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							z := b.FixAs[A]("z")
							all := b.Assume()
							b.Show(
								"it does on the whole field",
								By(
									nonzero.At(x),
									nonzero.At(y),
									nonzero.At(z),
									all,
									comm_monoid.AssocOn.Read(monoid).AsFact().At(x, y, z)))
						})),
					Case(
						"one is an identity",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							member := b.Assume()
							b.Show(
								"it is on the whole field",
								By(nonzero.At(x), member, comm_monoid.LeftIdentityOn.Read(monoid).AsFact().At(x)))
						})),
					Case(
						"the inverse of a nonzero element is its inverse in the group",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							member := b.Assume()
							b.Show(
								"a nonzero element of the field times its inverse is one",
								By(nonzero.At(x), member, MulLeftInverseOn.Read(F).AsFact().At(x)))
						})),
					Case(
						"the product commutes",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							both := b.Assume()
							b.Show(
								"it does on the whole field",
								By(nonzero.At(x), nonzero.At(y), both, comm_monoid.CommOn.Read(monoid).AsFact().At(x, y)))
						}))))
		}),
})}

// RestrictFieldUnits — the multiplicative group of a field restricted to a
// set H is the group on H under the field's product, one and inverse: a
// restriction keeps the operations and replaces the carrier.
var RestrictFieldUnits = restrictFieldUnitsThm{family.Add(registry.ProofEntry{
	Name: "RestrictFieldUnits",
	Key:  "prop_c6a634a965abb26a",
	Build: family.Theorem("∀F:field_ops(A). ∀H:set(A). "+
		"    restrict_group(field_units(F), H) = mk_group(F.mul, F.one, F.inv, H)",
		func(a *Argument, F *Expr[FieldOps[A]], H *Expr[Set[A]]) {
			a.Show(
				"the restriction keeps the operations of the nonzero elements, which are the field's",
				Simp(
					Fwd(group.RestrictGroupDef),
					Fwd(FieldUnitsDef),
					Fwd(group.GroupMulDef),
					Fwd(group.GroupOneDef),
					Fwd(group.GroupInvDef)),
				Refl())
		}),
})}

// SubringUnitsSubgroup — The units of a subring of a field are a subgroup of the nonzero members of any set that holds the subring, under the product of the field: a unit is not zero, and its inverse in the field is its inverse in the subring.
var SubringUnitsSubgroup = subringUnitsSubgroupThm{family.Add(registry.ProofEntry{
	Name: "SubringUnitsSubgroup",
	Key:  "prop_8ac446df22ea13ac",
	Reading: "The group is the nonzero members of E with the product, the one and the " +
		"inverse of the field; nothing is asked of E but that it holds the subring, so the " +
		"group need not be one. For E the field itself the units are a subgroup of its units.",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀B E:set(A).",
		Hypotheses: []string{
			"subring(field_ring(F), B)",
			"B ⊆ E",
		},
		Conclusion: "subgroup(restrict_group(field_units(F), E ∖ {F.zero}), " +
			"    {u:A | ring_unit(restrict_ring(field_ring(F), B), u)})",
	},
		func(a *Argument, F FieldFact[on.F], B, E *Expr[Set[A]], given Fact) {
			facts := a.Conjuncts(
				given,
				"a subring of the field",
				"inside the larger set")
			ring := a.Conjuncts(
				a.Unfolded(facts[0], comm_ring.SubringDef),
				"inside the field",
				"zero",
				"one",
				"sums",
				"negatives",
				"products")
			inField, one, products := ring[0], ring[2], ring[5]
			a.Show(
				"the four laws of a subgroup, a unit being a member with an inverse in the subring",
				Simp(
					Fwd(group.SubgroupDef),
					Fwd(ring_ideal.RingUnitDef),
					Fwd(group.RestrictGroupDef),
					Fwd(FieldUnitsDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(FieldRingDef)),
				SplitConjAll(
					Case(
						"a unit is a nonzero member of the larger set",
						Simp(Fwd(set_basic.SubsetDef)),
						Derive(func(b *Argument) {
							b.Fix("x")
							unit := b.Conjuncts(
								b.Assume(),
								"a member of the subring",
								"with an inverse there")
							_, inverse := b.Unpack(unit[1], "y")
							members := b.Have(
								"both lie in the field",
								"x ∈ F.carrier ∧ y ∈ F.carrier",
								BySets(inField, unit[0], inverse))
							nonzero := b.Have(
								"a factor of one is not zero",
								"x ≠ F.zero",
								ByArith(F, members, inverse))
							b.Show(
								"the subring lies in the larger set",
								BySets(nonzero, facts[1], unit[0]))
						})),
					Case(
						"one is a unit, its own inverse",
						Derive(func(b *Argument) {
							square := b.Have(
								"one times one is one",
								"F.one * F.one = F.one",
								ByArith(F))
							b.Show(
								"one lies in the subring",
								BySets(one, square))
						})),
					Case(
						"the product of two units is a unit, with the product of the inverses",
						Derive(func(b *Argument) {
							b.Fix("x")
							b.Fix("y")
							units := b.Conjuncts(
								b.Assume(),
								"the first unit",
								"the second unit")
							first := b.Conjuncts(
								units[0],
								"a member of the subring",
								"with an inverse there")
							second := b.Conjuncts(
								units[1],
								"a member of the subring",
								"with an inverse there")
							_, firstInverse := b.Unpack(first[1], "u")
							_, secondInverse := b.Unpack(second[1], "v")
							members := b.Have(
								"all four lie in the field",
								"x ∈ F.carrier ∧ y ∈ F.carrier ∧ u ∈ F.carrier ∧ v ∈ F.carrier",
								BySets(inField, first[0], second[0], firstInverse, secondInverse))
							closed := b.Have(
								"the subring holds the two products",
								"x * y ∈ B ∧ u * v ∈ B",
								By(products, first[0], second[0], firstInverse, secondInverse))
							regroup := b.Have(
								"the product regroups into the two products that are one",
								"(x * y) * (u * v) = (x * u) * (y * v) ∧ F.one * F.one = F.one",
								ByArith(F, members))
							inverse := b.Have(
								"the product of the inverses is the inverse of the product",
								"(x * y) * (u * v) = F.one",
								By(regroup, firstInverse, secondInverse))
							b.Show(
								"a member of the subring with an inverse there",
								BySets(closed, inverse))
						})),
					Case(
						"the inverse of a unit in the field is its inverse in the subring",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							unit := b.Conjuncts(
								b.Assume(),
								"a member of the subring",
								"with an inverse there")
							y, inverse := b.UnpackAs[A](unit[1], "y")
							members := b.Have(
								"both lie in the field",
								"x ∈ F.carrier ∧ y ∈ F.carrier",
								BySets(inField, unit[0], inverse))
							reciprocal := b.Have(
								"an inverse in a field is unique",
								"F.inv(x) = y ∧ F.inv(x) * x = F.one",
								ByArith(members, inverse, InvRightUniqueOn.Read(F).AsFact().At(x, y)))
							b.Show(
								"the inverse lies in the subring, and the unit is its inverse",
								BySets(reciprocal, unit[0], inverse))
						}))))
		}),
})}
