// power_index.go — in an abelian group whose members have finite order and whose ℓ-torsion is finite, the
// ℓ-th powers have finite index (TorsionPowerIndex): the ℓ-primary part meets every coset of the powers, and
// in it the divisible part, made of ℓ-th powers, has finite index.

package abelian_torsion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// TorsionPowerIndex — in an abelian group whose members have finite order
// and whose ℓ-torsion is finite, the ℓ-th powers have finite index. Every
// coset of the powers meets the ℓ-primary part
// (cyclic_group.PrimaryPowerRepresentative), an abelian group with the same
// ℓ-torsion whose members have ℓ-power order; there the divisible part, made
// of ℓ-th powers, already has finite index (DivisiblePartFiniteIndex).
var TorsionPowerIndex = torsionPowerIndexThm{family.Add(registry.ProofEntry{
	Name: "TorsionPowerIndex",
	Key:  "prop_7e70754e4504499f",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "pow", Text: "λx:A. λi:num. monoid_pow(G.mul, G.one, x, i)"},
			{Name: "part", Text: "restrict_group(G, group_primary_part(G, l))"},
			{Name: "divisible", Text: "group_divisible_part(«part», l)"},
			{Name: "powers", Text: "image(λx:A. «pow»(x, l), G.carrier)"},
			{Name: "smallCosets", Text: "left_cosets(«part».mul, «part».carrier, «divisible»)"},
			{Name: "expand", Text: "λS:set(A). set_mul(G.mul, image(λx:A. x, S), «powers»)"},
		}, Binders: "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"nat_prime(l)",
			"∀x:A. x ∈ G.carrier ⇒ (∃n:num. 0 < n ∧ «pow»(x, n) = G.one)",
			"finite(group_torsion(G, l))",
		},
		Conclusion: "finite(left_cosets(G.mul, G.carrier, «powers»))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		abelian abelian_group.AbelianGroupFact[on.G],
		l *Expr[Nat],
		prime, torsion, finite Fact,
	) {
		grp := abelian_group.GroupOn.Read(abelian)
		part := a.TermAs[GroupOps[A]]("«part»")
		primary := a.TermAs[Set[A]]("group_primary_part(G, l)")
		div := a.TermAs[Set[A]]("«divisible»")
		H := a.TermAs[Set[A]]("«powers»")
		pow := a.TermAs[Fun[A, A]]("λx:A. «pow»(x, l)")
		id := a.TermAs[Fun[A, A]]("λx:A. x")
		partAbelian := a.Have(
			"the primary part, a subgroup, is an abelian group",
			"abelian_group_on(«part»)",
			By(
				GroupPrimaryPartSubgroup.Read(abelian).At(l),
				abelian_group.SubgroupAbelian.Read(abelian).At(primary)))
		subGroup := abelian_group.GroupOn.Read(partAbelian)
		partFinite := a.Have(
			"its ℓ-torsion, the ℓ-torsion of G, is finite",
			"finite(group_torsion(«part», l))",
			By(Normalized, finite, PrimaryTorsionLayer.At(G, l, a.TermAs[Nat]("1")), nat_arith.PowOne.At(l)))
		layers := a.Have(
			"each member of the primary part lies in one of its ℓ^j-torsion layers",
			"«part».carrier ⊆ group_primary_part(«part», l)",
			By(PrimaryTorsionCover.At(G, l)))
		divSub := a.Have(
			"the divisible part of the primary part is a subgroup of it",
			"subgroup(«part», «divisible»)",
			By(partAbelian, DivisiblePartSubgroup.At(part, l)))
		roots := a.Have(
			"its members are ℓ-th powers of its members",
			"∀x:A. x ∈ «divisible» ⇒ (∃y:A. y ∈ «divisible» ∧ monoid_pow(«part».mul, «part».one, y, l) = x)",
			By(partAbelian, partFinite, DivisiblePartPowerSurjective.AsFact().At(part, l)))
		finiteIndex := a.Have(
			"it has finite index in the primary part",
			"finite(«smallCosets»)",
			By(partAbelian, layers, partFinite, DivisiblePartFiniteIndex.At(part, l)))
		powerGroup := a.Have(
			"the power image is a subgroup",
			"subgroup(G, «powers»)",
			By(
				abelian,
				group_homomorphism.PowerHomomorphism.At(G, l),
				group_homomorphism.ImageSubgroup.At(G, G, pow)))
		powCarrier := a.Have(
			"its powers belong to G",
			"«powers» ⊆ G.carrier",
			By(powerGroup, group.SubgroupSubset.At(G, H)))
		divCarrier := a.Have(
			"divisible elements belong to the primary group",
			"«divisible» ⊆ «part».carrier",
			By(divSub, group.SubgroupSubset.At(part, div)))
		smallByImage := a.Have(
			"the primary cosets are the image of the primary carrier",
			"«smallCosets» = image(λu:A. left_coset(«part».mul, u, «divisible»), «part».carrier)",
			By(subGroup, divCarrier, quotient_group.LeftCosetsImage.At(part, div), group.CosetMapDef))
		bigByImage := a.Have(
			"the power cosets are the image of the carrier",
			"left_cosets(G.mul, G.carrier, «powers») = image(λu:A. left_coset(G.mul, u, «powers»), G.carrier)",
			By(grp, powCarrier, quotient_group.LeftCosetsImage.At(G, H), group.CosetMapDef))
		inclusion := a.Have(
			"the inclusion of the primary part is a homomorphism",
			"group_homomorphism(«part», G, λx:A. x)",
			Simp(Fwd(group_homomorphism.GroupHomomorphism)),
			BySets(subGroup, grp, GroupPrimaryPartDef.At(G, l)))
		divPowers := a.Have(
			"every divisible element is a power in G",
			"∀x:A. x ∈ «divisible» ⇒ x ∈ «powers»",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				hx := b.Assume()
				_, root := b.ObtainAs[A](
					"take a root in the divisible subgroup",
					"∃y:A. y ∈ «divisible» ∧ monoid_pow(«part».mul, «part».one, y, l) = x",
					By(hx, roots))
				inG := b.Have(
					"the root lies in G and its l-th power is x",
					"y ∈ G.carrier ∧ «pow»(y, l) = x",
					BySets(
						b.Simplified(root, Fwd(group.RestrictGroupDef)),
						b.Simplified(divCarrier, Fwd(group.RestrictGroupDef)),
						GroupPrimaryPartDef.At(G, l)))
				b.Show(
					"this root witnesses the power image",
					BySets(inG))
			}))
		cover := a.Have(
			"each coset of the powers is the expansion of a primary coset",
			"∀x:A. x ∈ G.carrier ⇒ left_coset(G.mul, x, «powers») ∈ image(«expand», «smallCosets»)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				hx := b.Assume()
				n, order := b.ObtainAs[Nat](
					"take a positive exponent",
					"∃n:num. 0 < n ∧ «pow»(x, n) = G.one",
					By(hx, torsion.At(x)))
				y, _, relation := b.Obtain2As[A, A](
					"choose a primary representative",
					"∃y z:A. y ∈ G.carrier ∧ z ∈ G.carrier ∧ (∃i:num. «pow»(y, l ^ i) = G.one) ∧ y = x * «pow»(z, l)",
					By(
						order,
						prime,
						cyclic_group.PrimaryPowerRepresentative.Read(grp).At(b.MemberOf[on.G](x, hx), n, l)))
				primaryY := b.Have(
					"the representative belongs to the primary part",
					"y ∈ «part».carrier",
					Simp(Fwd(group.RestrictGroupDef)),
					BySets(relation, GroupPrimaryPartDef.At(G, l)))
				difference := b.Have(
					"the difference is an l-th power",
					"«pow»(z, l) ∈ «powers»",
					BySets(relation))
				inside := b.Have(
					"the primary representative belongs to this coset",
					"y ∈ left_coset(G.mul, x, «powers»)",
					Simp(Fwd(group.LeftCosetDef)),
					BySets(relation, difference))
				same := b.Have(
					"these two points define the same coset",
					"left_coset(G.mul, x, «powers») = left_coset(G.mul, y, «powers»)",
					By(
						grp,
						hx,
						relation,
						inside,
						powerGroup,
						powCarrier,
						group.InLeftCosetOn.At(G, x, y, H),
						group.LeftCosetEqOn.At(G, x, y, H)))

				member := b.Have(
					"the primary coset is in the finite family",
					"left_coset(«part».mul, y, «divisible») ∈ «smallCosets»",
					smallByImage.Rw(),
					BySets(primaryY))
				expands := b.Have(
					"multiplication by the power subgroup gives the whole coset",
					"«expand»(left_coset(«part».mul, y, «divisible»)) = left_coset(G.mul, y, «powers»)",
					By(
						inclusion,
						divSub,
						powerGroup,
						divPowers,
						primaryY,
						quotient_group.ImageLeftCosetMul.At(part, G, id, div, H, y)))
				b.Show(
					"the expanded coset has the required representative",
					By(
						member,
						expands,
						same,
						set_image.FunInImage.At(
							b.TermAs[Fun[Set[A], Set[A]]]("«expand»"),
							b.TermAs[Set[Set[A]]]("«smallCosets»"),
							b.TermAs[Set[A]]("left_coset(«part».mul, y, «divisible»)"))))
			}))
		images := a.TermAs[Set[Set[A]]]("image(«expand», «smallCosets»)")
		target := a.TermAs[Set[Set[A]]]("left_cosets(G.mul, G.carrier, «powers»)")
		subset := a.Have(
			"the expanded cosets cover the quotient",
			"left_cosets(G.mul, G.carrier, «powers») ⊆ image(«expand», «smallCosets»)",
			bigByImage.Rw(),
			Simp(Fwd(set_image.ImageSubsetIff)),
			By(cover))
		a.Show(
			"a subset of this finite image is finite",
			By(
				finiteIndex,
				subset,
				finite_set.FiniteImage.At(
					a.TermAs[Fun[Set[A], Set[A]]]("«expand»"), a.TermAs[Set[Set[A]]]("«smallCosets»")),
				finite_set.FiniteSubset.At(target, images)))
	}),
})}
