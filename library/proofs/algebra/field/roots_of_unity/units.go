// units.go — the cyclicity of the finite subgroups of the multiplicative
// group of a field, and the m-th roots of unity of a field holding a unit of
// order m, which are that unit's powers.

package roots_of_unity

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteSubgroupCyclic — every finite subgroup of the multiplicative group of
// a field is cyclic. H is a group under the field's operations, and for
// d > 0 the solutions of xᵈ = 1 in H are among the field's, which number
// at most d (finite_field.RootsOfUnityBound); so the counting criterion
// (cyclic_group.CyclicCriterion) applies.
var FiniteSubgroupCyclic = finiteSubgroupCyclicThm{family.Add(registry.ProofEntry{
	Name: "FiniteSubgroupCyclic",
	Key:  "prop_707050bca54863c4",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀H:set(A).",
		Hypotheses: []string{
			"subgroup(field_units(F), H)",
			"finite(H)",
		},
		Conclusion: "cyclic_group(restrict_group(field_units(F), H))",
	}, func(a *Argument, F field.FieldFact[on.F], H *Expr[Set[A]], subgroup, finite Fact) {
		units := abelian_group.GroupOn.Read(field.FieldUnitsAbelianGroupOn.Read(F))
		record := a.Have(
			"restricted to H, the group of nonzero elements keeps the field's product, one and inverse",
			"restrict_group(field_units(F), H) = mk_group(F.mul, F.one, F.inv, H)",
			Cite(field.RestrictFieldUnits))
		groupOnH := a.Have(
			"H is a group under the field's operations, being a subgroup of the nonzero elements",
			"group_on(mk_group(F.mul, F.one, F.inv, H))",
			By(record, subgroup, group.SubgroupGroupOn.Read(units)))
		fewRoots := a.Have(
			"for d > 0, x ^ d = 1 has at most d solutions in H",
			"∀d:num. 0 < d ⇒ card({x:A | x ∈ H ∧ monoid_pow(F.mul, F.one, x, d) = F.one}) ≤ d",
			Derive(func(b *Argument) {
				d := b.FixAs[Nat]()
				positive := b.Assume()
				rootsInH := b.TermAs[Set[A]]("{x:A | x ∈ H ∧ monoid_pow(F.mul, F.one, x, d) = F.one}")
				rootsInF := b.TermAs[Set[A]]("{x:A | x ∈ F.carrier ∧ monoid_pow(F.mul, F.one, x, d) = F.one}")
				among := b.Have(
					"H lies among the nonzero elements, so the solutions in H are solutions in the field",
					"{x:A | x ∈ H ∧ monoid_pow(F.mul, F.one, x, d) = F.one} ⊆ "+
						"{x:A | x ∈ F.carrier ∧ monoid_pow(F.mul, F.one, x, d) = F.one}",
					BySets(subgroup, group.SubgroupSubset))
				b.Show(
					"and those number at most d",
					ByArith(
						positive,
						among,
						finite_field.RootsOfUnityBound.Read(F).At(d),
						cardinality.CardSubset.At(rootsInH, rootsInF)))
			}))
		a.Show(
			"so, by the counting criterion, the group on H is cyclic",
			record.Rw(),
			By(finite, groupOnH, fewRoots, cyclic_group.CyclicCriterion))
	}),
})}

// FiniteFieldUnitsCyclic — the multiplicative group of a finite field is
// cyclic: its nonzero elements are a finite subgroup of that group, all of
// it (FiniteSubgroupCyclic).
var FiniteFieldUnitsCyclic = finiteFieldUnitsCyclicThm{family.Add(registry.ProofEntry{
	Name: "FiniteFieldUnitsCyclic",
	Key:  "prop_a280fd1bda20723c",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A).",
		Hypotheses: []string{
			"finite(F.carrier)",
		},
		Conclusion: "cyclic_group(field_units(F))",
	}, func(a *Argument, F field.FieldFact[on.F], finite Fact) {
		nonzero := a.TermAs[Set[A]]("F.carrier ∖ {F.zero}")
		whole := a.Have(
			"restricted to all the nonzero elements, the group is itself",
			"restrict_group(field_units(F), F.carrier ∖ {F.zero}) = field_units(F)",
			Simp(Fwd(field.RestrictFieldUnits), Rev(field.FieldUnitsDef)),
			Refl())
		a.Show(
			"the nonzero elements are a finite subgroup of the group they form",
			By(
				finite,
				whole,
				group.CarrierSubgroupOn.Read(abelian_group.GroupOn.Read(field.FieldUnitsAbelianGroupOn.Read(F))),
				finite_set.FiniteDiff.At(a.TermAs[Set[A]]("F.carrier"), a.TermAs[Set[A]]("{F.zero}")),
				FiniteSubgroupCyclic.Read(F).At(nonzero)))
	}),
})}

// RootOfUnityIsPower — in a field, every m-th root of unity is a power of a
// unit of order m: the powers ω⁰, …, ωᵐ⁻¹ are m distinct m-th roots of
// unity, and a field has at most m of them, so they are all of them.
var RootOfUnityIsPower = rootOfUnityIsPowerThm{family.Add(registry.ProofEntry{
	Name: "RootOfUnityIsPower",
	Key:  "prop_ddf0dfbc84da9237",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀ω z:A. ∀m:num.",
		Hypotheses: []string{
			"ω ∈ field_units(F).carrier",
			"group_element_order(field_units(F), ω) = m",
			"0 < m",
			"z ∈ F.carrier",
			"monoid_pow(F.mul, F.one, z, m) = F.one",
		},
		Conclusion: "∃j:num. j < m ∧ z = monoid_pow(F.mul, F.one, ω, j)",
		Abbrev: Abbrev{
			{Name: "powers", Text: "image(λk:num. monoid_pow(F.mul, F.one, ω, k), {k:num | k < m})"},
			{Name: "roots", Text: "{x:A | x ∈ F.carrier ∧ monoid_pow(F.mul, F.one, x, m) = F.one}"},
		},
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			ω, z *Expr[A],
			m *Expr[Nat],
			unit, order, positive, zIn, zRoot Fact,
		) {
			units := abelian_group.GroupOn.Read(field.FieldUnitsAbelianGroupOn.Read(F))
			size := a.Have(
				"ω has m distinct powers below its order",
				"has_size(«powers», m)",
				By(
					positive,
					order,
					unit,
					cyclic_group.CardCyclicSubgroup.Read(units).AsFact().At(ω),
					cyclic_group.CyclicSubgroupPowersBelowOrder.Read(units).AsFact().At(ω)))
			powerRoots := a.Have(
				"every power of ω is an m-th root of unity",
				"∀k:num. monoid_pow(F.mul, F.one, ω, k) ∈ «roots»",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					cycle := b.Have(
						"the m-th power of ωᵏ is ω to the power mk, which is 1",
						"monoid_pow(F.mul, F.one, monoid_pow(F.mul, F.one, ω, k), m) = F.one",
						By(
							order,
							unit,
							group.PowPow.Read(units).AsFact().At(ω, k, m),
							cyclic_group.PowOrderMulIsOne.Read(units).AsFact().At(ω, k),
							nat_arith.MulSym.At(k, m)))
					b.Show(
						"ωᵏ is a unit, so it lies in the field",
						BySets(cycle, unit, group.PowIn.Read(units).AsFact().At(ω, k)))
				}))
			inclusion := a.Have(
				"the powers below m are m-th roots of unity",
				"«powers» ⊆ «roots»",
				By(powerRoots, set_image.ImageSubsetIff))
			count := a.Have(
				"a field has at most m m-th roots of unity, no more than the powers",
				"finite(«roots») ∧ card(«roots») ≤ card(«powers»)",
				By(
					positive,
					size,
					finite_field.RootsOfUnityBound.Read(F).At(m),
					cardinality.HasSizeDef.At(a.TermAs[Set[A]]("«powers»"), m)))
			all := a.Have(
				"so the powers are all the m-th roots of unity",
				"«powers» = «roots»",
				By(inclusion, count, cardinality.CardSubsetLe))
			a.Show(
				"z is one of them",
				BySets(zRoot, all, zIn))
		}),
})}
