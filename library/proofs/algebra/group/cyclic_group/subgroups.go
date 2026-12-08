// subgroups.go — the subgroups of a cyclic group, the images of one,
// commutativity, and the functions on one invariant under a generator.

package cyclic_group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// generator opens an argument about a cyclic group G: it takes a generator
// g of G, returned as a member of G beside the equation
// G.carrier = cyclic_subgroup(G, g).
func generator(a *Argument, cyclic Fact) (*Member[A, on.G], Fact) {
	g, generates := a.ObtainAs[A](
		"let g generate G",
		"∃g:A. g ∈ G.carrier ∧ G.carrier = cyclic_subgroup(G, g)",
		By(cyclic, CyclicGroupDef))
	parts := a.Conjuncts(
		generates,
		"g lies in G",
		"and G is its powers and their inverses")
	return a.MemberOf[on.G](g, parts[0]), parts[1]
}

// SubgroupOfCyclic — every subgroup H of a cyclic group is cyclic. Let g
// generate G: the powers of g lying in H are those at the multiples of
// one exponent d (group.PowInSubgroupIffDivides), and H is the subgroup gᵈ
// generates in it. A member of H is gⁿ or the inverse of gⁿ, so gⁿ
// lies in H, n is a multiple d · k, and gⁿ is (gᵈ)ᵏ; and gᵈ, a
// member of the group H, generates a subgroup of it.
var SubgroupOfCyclic = subgroupOfCyclicThm{family.Add(registry.ProofEntry{
	Name: "SubgroupOfCyclic",
	Key:  "prop_7ec12fc7a933d759",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀H:set(A).",
		Hypotheses: []string{
			"cyclic_group(G)",
			"subgroup(G, H)",
		},
		Conclusion: "cyclic_group(restrict_group(G, H))",
	},
		func(a *Argument, grp group.GroupFact[on.G], H *Expr[Set[A]], cyclic, subgroup Fact) {
			gm, generates := generator(a, cyclic)
			d, exponents := a.UnpackAs[Nat](
				GroupPremises(subgroup, group.PowInSubgroupIffDivides.Read(grp).At(gm, H)),
				"d")
			onH := a.Have(
				"H is a group under the operations of G",
				"group_on(restrict_group(G, H))",
				By(grp, subgroup, group.SubgroupGroupOn))
			dIn := a.Have(
				"g ^ d lies in H, d dividing itself",
				"monoid_pow(G.mul, G.one, g, d) ∈ H",
				By(exponents.At(d), nat_divides.DividesRefl))
			dm := a.MemberOf[on.Any](a.TermAs[A]("monoid_pow(G.mul, G.one, g, d)"), dIn)
			generated := a.Have(
				"g ^ d, a member of the group H, generates a subgroup of it",
				"cyclic_subgroup(restrict_group(G, H), monoid_pow(G.mul, G.one, g, d)) ⊆ H",
				By(CyclicSubgroupSubgroup.Read(onH).At(dm), group.SubgroupSubset))
			covered := a.Have(
				"every member of H is a power of g ^ d or the inverse of one",
				"∀y:A. y ∈ H ⇒ y ∈ cyclic_subgroup(restrict_group(G, H), monoid_pow(G.mul, G.one, g, d))",
				Derive(func(b *Argument) {
					b.FixAs[A]("y")
					yIn := b.Assume()
					yInG := b.Have(
						"y lies in G, so it is a power of g or the inverse of one",
						"y ∈ cyclic_subgroup(G, g)",
						By(generates, yIn, subgroup, group.SubgroupSubset, set_basic.SubsetDef))
					n, form := b.UnpackAs[Nat](b.Unfolded(yInG, CyclicSubgroupDef), "n")
					powerIn := b.Have(
						"either way g ^ n lies in H, which is closed under inverses",
						"monoid_pow(G.mul, G.one, g, n) ∈ H",
						By(form, yIn, subgroup, group.SubgroupInvIffOn.Read(grp).At(H, group.PowIn.Read(grp).At(gm, n))))
					k, multiple := b.ObtainAs[Nat](
						"so d divides n: n is d · k",
						"∃k:num. n = d * k",
						By(exponents.At(n), powerIn, nat_divides.DividesFactor))
					b.Show(
						"and g ^ n is (g ^ d) ^ k",
						Unfold(CyclicSubgroupDef),
						By(form, multiple, group.PowPow.Read(grp).At(gm, d, k)))
				}))
			whole := a.Have(
				"so H is the subgroup g ^ d generates in it",
				"H = cyclic_subgroup(restrict_group(G, H), monoid_pow(G.mul, G.one, g, d))",
				BySets(generated, covered))
			a.Show(
				"so g ^ d generates the group H",
				By(onH, dIn, whole, CyclicGroupDef))
		}),
})}

// MapCyclicSubgroup — a homomorphism carries the subgroup x generates onto
// the subgroup f(x) generates: it takes xⁿ to f(x)ⁿ
// (group_homomorphism.MapPow), and the inverse of xⁿ to the inverse of
// f(x)ⁿ.
var MapCyclicSubgroup = mapCyclicSubgroupThm{family.Add(registry.ProofEntry{
	Name: "MapCyclicSubgroup",
	Key:  "prop_3484660d7c92cc10",
	Build: group_homomorphism.GroupHomomorphism.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "image(f, cyclic_subgroup(G, x)) = cyclic_subgroup(H, f(x))",
	},
		func(a *Argument, hom group_homomorphism.GroupHomomorphismFact[on.G, on.H], x *Member[A, on.G]) {
			source := group_homomorphism.Source.Read(hom)
			inverses := a.Have(
				"f carries the inverse of each power of x to the inverse of the power of f(x)",
				"∀n:num. f(G.inv(monoid_pow(G.mul, G.one, x, n))) = H.inv(monoid_pow(H.mul, H.one, f(x), n))",
				a.ForEach(func(n *Expr[Nat]) Action {
					return By(
						group_homomorphism.MapInv.Read(hom).At(group.PowIn.Read(source).At(x, n)),
						group_homomorphism.MapPow.Read(hom).At(x, n))
				}))
			a.Show(
				"both sides are the powers of f(x) and their inverses, f carrying x ^ n to f(x) ^ n",
				Unfold(CyclicSubgroupDef),
				BySets(hom, x, group_homomorphism.MapPow, inverses))
		}),
})}

// ImageOfCyclic — a homomorphism onto H carries a cyclic group to a cyclic
// group: if g generates G, H is the image of the subgroup g generates,
// which is the subgroup f(g) generates (MapCyclicSubgroup).
var ImageOfCyclic = imageOfCyclicThm{family.Add(registry.ProofEntry{
	Name: "ImageOfCyclic",
	Key:  "prop_78ddd324446cac28",
	Build: group_homomorphism.GroupHomomorphism.Law(Statement{
		Hypotheses: []string{
			"image(f, G.carrier) = H.carrier",
			"cyclic_group(G)",
		},
		Conclusion: "cyclic_group(H)",
	},
		func(a *Argument, hom group_homomorphism.GroupHomomorphismFact[on.G, on.H], onto, cyclic Fact) {
			gm, generates := generator(a, cyclic)
			whole := a.Have(
				"H is the image of the subgroup g generates, which is the subgroup f(g) generates",
				"H.carrier = cyclic_subgroup(H, f(g))",
				By(Normalized, onto, generates, MapCyclicSubgroup.Read(hom).At(gm)))
			a.Show(
				"so f(g) generates H",
				By(
					whole,
					group_homomorphism.Target.Read(hom),
					group_homomorphism.MapIn.Read(hom).At(gm),
					CyclicGroupDef))
		}),
})}

// CyclicAbelian — a cyclic group is abelian. With g a generator, every
// member is a power gⁿ or its inverse; two powers commute, gᵐ · gⁿ and
// gⁿ · gᵐ both being gᵐ⁺ⁿ, and the inverse of an element commutes with
// whatever the element commutes with.
var CyclicAbelian = cyclicAbelianThm{family.Add(registry.ProofEntry{
	Name: "CyclicAbelian",
	Key:  "prop_95426a9e12a26c17",
	Build: group.GroupOn.Law(Statement{
		Hypotheses: []string{"cyclic_group(G)"},
		Conclusion: "abelian_group_on(G)",
		Abbrev:     Abbrev{{Name: "pow", Text: "λx:A. λi:num. monoid_pow(G.mul, G.one, x, i)"}},
	},
		func(a *Argument, grp group.GroupFact[on.G], cyclic Fact) {
			g, generates := generator(a, cyclic)
			inverse := a.Have(
				"the inverse of an element commutes with whatever the element commutes with",
				"∀x y:A. x ∈ G.carrier ∧ y ∈ G.carrier ∧ x * y = y * x ⇒ G.inv(x) * y = y * G.inv(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					parts := b.Conjuncts(
						b.Assume(),
						"x lies in G",
						"y lies in G",
						"x and y commute")
					xm, ym := b.MemberOf[on.G](x, parts[0]), b.MemberOf[on.G](y, parts[1])
					xInv := group.InvIn.Read(grp).At(xm)
					b.Show(
						"x · (x⁻¹ · y) and x · (y · x⁻¹) are both y, and x cancels",
						By(
							parts[2],
							group.LeftCancelOn.Read(grp).At(
								xm,
								group.MulIn.Read(grp).At(xInv, ym),
								group.MulIn.Read(grp).At(ym, xInv)),
							group.MulInvCancelLeftOn.Read(grp).At(xm, ym),
							group.AssocOn.Read(grp).At(xm, ym, xInv),
							group.MulInvCancelRightOn.Read(grp).At(xm, ym)))
				}))
			powers := a.Have(
				"powers of g commute and so do their inverses",
				"∀m n:num. "+
					"    «pow»(g, m) * «pow»(g, n) = «pow»(g, n) * «pow»(g, m) ∧ "+
					"    G.inv(«pow»(g, m)) * «pow»(g, n) = «pow»(g, n) * G.inv(«pow»(g, m)) ∧ "+
					"    G.inv(«pow»(g, m)) * G.inv(«pow»(g, n)) = G.inv(«pow»(g, n)) * G.inv(«pow»(g, m))",
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					n := b.FixAs[Nat]("n")
					gm, gn := group.PowIn.Read(grp).At(g, m), group.PowIn.Read(grp).At(g, n)
					gnInv := group.InvIn.Read(grp).At(gn)
					commute := b.Have(
						"gᵐ · gⁿ and gⁿ · gᵐ are both gᵐ⁺ⁿ",
						"«pow»(g, m) * «pow»(g, n) = «pow»(g, n) * «pow»(g, m)",
						By(
							nat_arith.AddSym.At(m, n),
							group.PowAdd.Read(grp).At(g, m, n),
							group.PowAdd.Read(grp).At(g, n, m)))
					mixed := b.Have(
						"so the inverse of gᵐ commutes with gⁿ, and the inverse of gⁿ with gᵐ",
						"G.inv(«pow»(g, m)) * «pow»(g, n) = «pow»(g, n) * G.inv(«pow»(g, m)) ∧ "+
							"G.inv(«pow»(g, n)) * «pow»(g, m) = «pow»(g, m) * G.inv(«pow»(g, n))",
						By(commute, gm, gn, inverse.At(gm, gn), inverse.At(gn, gm)))
					b.Show(
						"and the inverse of gᵐ with the inverse of gⁿ",
						By(commute, mixed, gm, gnInv, inverse.At(gm, gnInv)))
				}))
			members := a.Have(
				"every member of G is a power of g or the inverse of one",
				"∀x:A. x ∈ G.carrier ⇒ ∃n:num. x = «pow»(g, n) ∨ x = G.inv(«pow»(g, n))",
				BySets(generates, CyclicSubgroupDef))
			commutes := a.Have(
				"any two members of G commute",
				"∀x y:A. x ∈ G.carrier ∧ y ∈ G.carrier ⇒ x * y = y * x",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					both := b.Conjuncts(
						b.Assume(),
						"x lies in G",
						"y lies in G")
					m, xForm := b.UnpackAs[Nat](GroupPremises(both[0], members.At(x)), "m")
					n, yForm := b.UnpackAs[Nat](GroupPremises(both[1], members.At(y)), "n")
					b.Show(
						"x and y are powers of g or their inverses, which commute in each case",
						By(xForm, yForm, powers.At(m, n), powers.At(n, m)))
				}))
			a.Show(
				"so G is abelian",
				By(commutes, grp, abelian_group.AbelianGroupOn))
		}),
})}

// CyclicGeneratorCentral — a generator of a group commutes with every
// member: the group it generates is cyclic, hence abelian (CyclicAbelian).
var CyclicGeneratorCentral = cyclicGeneratorCentralThm{family.Add(registry.ProofEntry{
	Name: "CyclicGeneratorCentral",
	Key:  "prop_5ee5a15c305aa89d",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀s:A. ∀x:A.",
		Hypotheses: []string{
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
			"x ∈ G.carrier",
		},
		Conclusion: "s * x = x * s",
	},
		func(a *Argument, grp group.GroupFact[on.G], s *Expr[A], x *Expr[A], given Fact) {
			parts := a.Conjuncts(
				given,
				"s lies in G",
				"s generates G",
				"x lies in G")
			abelian := a.Have(
				"G is cyclic, hence abelian",
				"abelian_group_on(G)",
				By(grp, parts[0], parts[1], CyclicGroupDef, CyclicAbelian))
			a.Show(
				"in an abelian group s commutes with x",
				By(parts[0], parts[2], abelian_group.CommOn.Read(abelian)))
		}),
})}

// GeneratorInvariantConstant — a function on a group generated by s that
// is invariant under right multiplication by s is constant: it is
// invariant under every power of s, and every member is a power sⁿ = 1 · sⁿ
// or an inverse (sⁿ)⁻¹, whose product with sⁿ is 1.
var GeneratorInvariantConstant = generatorInvariantConstantThm{family.Add(registry.ProofEntry{
	Name: "GeneratorInvariantConstant",
	Key:  "prop_304b6a29bfe27104",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀s:A. ∀f:(A → B). ∀x:A.",
		Hypotheses: []string{
			"s ∈ G.carrier",
			"G.carrier = cyclic_subgroup(G, s)",
			"∀y:A. y ∈ G.carrier ⇒ f(y * s) = f(y)",
			"x ∈ G.carrier",
		},
		Conclusion: "f(x) = f(G.one)",
		Abbrev:     Abbrev{{Name: "pow", Text: "λx:A. λi:num. monoid_pow(G.mul, G.one, x, i)"}},
	},
		func(a *Argument, grp group.GroupFact[on.G], s *Expr[A], f *Arrow[A, B], x *Expr[A], given Fact) {
			parts := a.Conjuncts(
				given,
				"s lies in G",
				"s generates G",
				"f is invariant under s",
				"x lies in G")
			sIn, generates, invariant, xIn := parts[0], parts[1], parts[2], parts[3]
			sm := a.MemberOf[on.G](s, sIn)
			powers := a.Have(
				"f is invariant under every power of s",
				"∀n:num. ∀y:A. y ∈ G.carrier ⇒ f(y * «pow»(s, n)) = f(y)",
				Derive(func(b *Argument) {
					b.Induct("n")
					b.Base(
						"s⁰ is the identity",
						By(Normalized, grp, group.RightIdentityOn, comm_monoid.MonoidPowDef))
					b.Step(
						"y sⁿ⁺¹ is (y s) sⁿ, and f is invariant under s and under sⁿ",
						func(c *Argument, ih Fact) {
							y := c.FixAs[A]("y")
							yIn := c.Assume()
							c.Show(
								"by invariance under sⁿ at y s, then under s at y",
								By(
									yIn,
									invariant,
									ih,
									comm_monoid.MonoidPowDef,
									At(group.AssocOn.Read(grp), y, s, c.TermAs[A]("«pow»(s, n)")),
									group.MulIn.Read(grp).At(c.MemberOf[on.G](y, yIn), sm),
									group.PowIn.Read(grp).At(sm, c.TermAs[Nat]("n"))))
						})
				}))
			n, form := a.UnpackAs[Nat](
				a.Unfolded(a.Have(
					"x is a power of s or the inverse of one",
					"x ∈ cyclic_subgroup(G, s)",
					By(Normalized, generates, xIn)), CyclicSubgroupDef),
				"n")
			power := group.PowIn.Read(grp).At(sm, n)
			a.Show(
				"sⁿ is 1 · sⁿ, and (sⁿ)⁻¹ · sⁿ is 1",
				By(
					form,
					power,
					powers.At(n),
					group.OneIn.Read(grp),
					group.InvIn.Read(grp).At(power),
					group.LeftIdentityOn.Read(grp).At(power),
					group.LeftInverseOn.Read(grp).At(power)))
		}),
})}
