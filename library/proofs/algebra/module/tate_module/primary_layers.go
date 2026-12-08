// primary_layers.go — the ℓ-primary part of an abelian group with finite
// ℓ-torsion has the finite-layer structure, and where the ℓ-th power is
// onto, the ℓ^r-torsion is a product of cyclic groups of the Tate rank.

package tate_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimaryPartLayerStructure — the ℓ-primary part of an abelian group with
// finite ℓ-torsion has the finite-layer structure: its divisible part is an
// ℓ-divisible subgroup of finite index whose ℓ^k-torsion is (ℤ/ℓ^k)^s, and its
// Tate module is free of rank s. The primary part is abelian with the same
// ℓ-torsion, and each of its members lies in one of its ℓ^j-torsion layers,
// so FiniteLayerStructure applies to it.
var PrimaryPartLayerStructure = primaryPartLayerStructureThm{family.Add(registry.ProofEntry{
	Name: "PrimaryPartLayerStructure",
	Key:  "prop_3369eebe1548dc37",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "part", Text: "restrict_group(G, group_primary_part(G, l))"},
			{Name: "divisible", Text: "group_divisible_part(«part», l)"},
		},
		Binders: "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"nat_prime(l)",
			"finite(group_torsion(G, l))",
		},
		Conclusion: "subgroup(«part», «divisible») ∧ " +
			"(∀x:A. " +
			"    x ∈ «divisible» ⇒ (∃y:A. y ∈ «divisible» ∧ monoid_pow(«part».mul, «part».one, y, l) = x)) ∧ " +
			"finite(left_cosets(«part».mul, «part».carrier, «divisible»)) ∧ " +
			"(∃s:num. " +
			"    (∀k:num. " +
			"        group_isomorphic(restrict_group(«part», «divisible» ∩ group_torsion(«part», l ^ k)), " +
			"            cyclic_power_group(l ^ k, s))) ∧ " +
			"    (∃e:(num → num → A). " +
			"        indexed_module_basis(adic_integer_ring(l), tate_module(«part», l), s, e)))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		abelian abelian_group.AbelianGroupFact[on.G],
		l *Expr[Nat],
		prime, finite Fact,
	) {
		part := a.TermAs[GroupOps[A]]("«part»")
		restricted := a.Conjuncts(
			GroupPremises(abelian, TateModulePrimaryPart.At(G, l)),
			"the primary part is abelian",
			"with the same ℓ-torsion",
			"and the same Tate module")
		cover := a.Have(
			"each member of the primary part lies in one of its ℓ^j-torsion layers",
			"«part».carrier ⊆ group_primary_part(«part», l)",
			By(abelian_torsion.PrimaryTorsionCover.At(G, l)))
		partFinite := a.Have(
			"its ℓ-torsion, the ℓ-torsion of G, is finite",
			"finite(group_torsion(«part», l))",
			By(Normalized, restricted[1], finite))
		a.Show(
			"a group of ℓ-power order with finite ℓ-torsion has the finite-layer structure",
			By(GroupPremises(prime, restricted[0], cover, partFinite, FiniteLayerStructure.At(part, l))))
	}),
})}

// DivisibleTorsionLayers — in an abelian group with finite ℓ-torsion whose
// ℓ-th power is onto, the ℓ^r-torsion is a product of d cyclic groups of
// order ℓ^r, d the rank of the Tate module. Every power ℓ^k is then onto, so
// the whole ℓ-primary part is divisible: its divisible part is all of it,
// whose ℓ^r-torsion is the ℓ^r-torsion of the group, and the rank its layers
// share is the rank of the Tate module.
var DivisibleTorsionLayers = divisibleTorsionLayersThm{family.Add(registry.ProofEntry{
	Name: "DivisibleTorsionLayers",
	Key:  "prop_19436d5114df25c",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "pow", Text: "λx:A. λi:num. monoid_pow(G.mul, G.one, x, i)"},
			{Name: "part", Text: "restrict_group(G, group_primary_part(G, l))"},
			{Name: "divisible", Text: "group_divisible_part(«part», l)"},
			{Name: "tors", Text: "λr:num. group_torsion(«part», l ^ r)"},
			{Name: "basis", Text: "λd:num. λe:(num → num → A). " +
				"    indexed_module_basis(adic_integer_ring(l), tate_module(G, l), d, e)"},
		}, Binders: "∀G:group_ops(A). ∀l d r:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"nat_prime(l)",
			"finite(group_torsion(G, l))",
			"∀x:A. x ∈ G.carrier ⇒ (∃y:A. y ∈ G.carrier ∧ «pow»(y, l) = x)",
			"∃e:(num → num → A). «basis»(d, e)",
		},
		Conclusion: "group_isomorphic(restrict_group(G, group_torsion(G, l ^ r)), " +
			"    cyclic_power_group(l ^ r, d))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		abelian abelian_group.AbelianGroupFact[on.G],
		l, d, r *Expr[Nat],
		prime, finite, onto, basis Fact,
	) {
		grp := abelian_group.GroupOn.Read(abelian)
		same := a.Have(
			"the primary part has the same power kernels",
			"∀j:num. «tors»(j) = group_torsion(G, l ^ j)",
			By(abelian_torsion.PrimaryTorsionLayer.AsFact().At(G, l)))
		structure := a.Conjuncts(
			GroupPremises(abelian, prime, finite, PrimaryPartLayerStructure.At(G, l)),
			"the divisible part is a subgroup of the primary part",
			"its members are ℓ-th powers of its members",
			"it has finite index",
			"and its torsion layers have a common rank")
		powers := a.Have(
			"every iterated power is onto",
			"∀k:num. ∀x:A. x ∈ G.carrier ⇒ (∃y:A. y ∈ G.carrier ∧ «pow»(y, l ^ k) = x)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Induct(k)
				b.Base(
					"the first-power map is the identity",
					func(c *Argument) {
						x := c.FixAs[A]("x")
						hx := c.Assume()
						c.Show(
							"use x as its own root",
							Witness(x),
							By(Normalized, grp, hx, nat_arith.NatPow, group.PowOne.At(G, x)))
					})
				b.Step(
					"take one l-th root and then a root of the previous order",
					func(c *Argument, ih Fact) {
						x := c.FixAs[A]("x")
						hx := c.Assume()
						y, root := c.ObtainAs[A](
							"choose an l-th root",
							"∃y:A. y ∈ G.carrier ∧ «pow»(y, l) = x",
							By(hx, onto.At(x)))
						z, prev := c.ObtainAs[A](
							"take a root of this root",
							"∃z:A. z ∈ G.carrier ∧ «pow»(z, l ^ k) = y",
							By(root, ih.At(y)))
						c.Show(
							"powers multiply in the cyclic subgroup",
							Witness(z),
							By(
								Normalized,
								grp,
								root,
								prev,
								nat_arith.NatPow,
								nat_arith.MulSym.At(l, c.TermAs[Nat]("l ^ k")),
								group.PowPow.At(G, z, c.TermAs[Nat]("l ^ k"), l)))
					})
			}))
		full := a.Have(
			"the full primary group is divisible",
			"«divisible» = «part».carrier",
			Simp(Fwd(set_basic.Extension), Fwd(abelian_torsion.GroupDivisiblePartDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Iff()
				b.Forward(
					"a divisible element lies in the carrier",
					func(c *Argument, hx Fact) {
						c.Show(
							"read the first condition",
							BySets(hx))
					})
				b.Backward(
					"every primary element has primary roots of all orders",
					func(c *Argument, hx Fact) {
						j, kills := c.ObtainAs[Nat](
							"choose the primary exponent of x",
							"∃j:num. «pow»(x, l ^ j) = G.one",
							BySets(hx, abelian_torsion.GroupPrimaryPartDef.At(G, l)))
						roots := c.Have(
							"roots at each power still have primary order",
							"∀k:num. ∃y:A. y ∈ «part».carrier ∧ monoid_pow(«part».mul, «part».one, y, l ^ k) = x",
							Derive(func(g *Argument) {
								k := g.FixAs[Nat]("k")
								y, root := g.ObtainAs[A](
									"take a root in G",
									"∃y:A. y ∈ G.carrier ∧ «pow»(y, l ^ k) = x",
									BySets(hx, powers.At(k, x), abelian_torsion.GroupPrimaryPartDef.At(G, l)))
								dies := g.Have(
									"multiplying the two orders kills the root",
									"«pow»(y, l ^ (k + j)) = G.one",
									By(
										Normalized,
										grp,
										root,
										kills,
										nat_arith.PowAdd.At(l, k, j),
										group.PowPow.At(G, y, g.TermAs[Nat]("l ^ k"), g.TermAs[Nat]("l ^ j"))))
								yprimary := g.Have(
									"the sum of indices witnesses primary membership",
									"∃i:num. «pow»(y, l ^ i) = G.one",
									Witness(g.TermAs[Nat]("k + j")),
									By(dies))
								g.Show(
									"the restricted power has the same value",
									Witness(y),
									Simp(Fwd(group.RestrictGroupDef)),
									BySets(root, yprimary, abelian_torsion.GroupPrimaryPartDef.At(G, l)))
							}))
						c.Show(
							"these roots give membership in the divisible part",
							BySets(hx, roots))
					})
			}))
		s, model := a.UnpackAs[Nat](structure[3], "s")
		e, dBasis := a.UnpackAs[Fun[Nat, Fun[Nat, A]]](basis, "e")
		f, sBasis := a.ObtainAs[Fun[Nat, Fun[Nat, A]]](
			"transport the structural basis to the same module",
			"∃f:(num → num → A). «basis»(s, f)",
			By(Normalized, model, abelian, TateModulePrimaryPart.At(G, l)))
		pos := a.Have(
			"l is positive",
			"0 < l",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		laws := a.Have(
			"this is a module in characteristic zero",
			"module_on(adic_integer_ring(l), tate_module(G, l)) ∧ characteristic_zero(adic_integer_ring(l))",
			By(prime, pos, abelian, TateModuleOn.AsFact().At(G, l), adic_integers.AdicIntegerRing.At(l)))
		sameRank := a.Have(
			"the ranks agree",
			"s = d",
			By(
				laws,
				sBasis,
				dBasis,
				module_dimension.CharacteristicZeroBasisLength.AsFact().At(
					a.TermAs[module_dimension.RingOps[Fun[Nat, Int]]]("adic_integer_ring(l)"),
					a.TermAs[module_dimension.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("tate_module(G, l)"),
					s,
					d,
					f,
					e)))
		sub := a.Have(
			"the torsion kernel already lies in the divisible part",
			"«divisible» ∩ «tors»(r) = «tors»(r)",
			full.Rw(),
			Simp(Fwd(abelian_torsion.GroupTorsionDef)),
			BySets())
		ident := a.Have(
			"the restriction here is the torsion subgroup of G",
			"restrict_group(«part», «divisible» ∩ «tors»(r)) = restrict_group(G, group_torsion(G, l ^ r))",
			sub.Rw(),
			Simp(Fwd(same), Fwd(group.RestrictGroupDef)),
			Refl())
		a.Show(
			"read the structural isomorphism at r",
			By(model, sameRank, ident))
	}),
})}
