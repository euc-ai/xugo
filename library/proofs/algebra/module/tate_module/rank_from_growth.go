// rank_from_growth.go — the rank of the Tate module read off the fixed-point counts of the ℓ^k-th iterates
// (GrowthSlopeIsRank), in the three phases of its argument: the group is ℓ-primary with finite ℓ-torsion;
// late levels hold the ℓ²-torsion and meet every coset of the divisible part; adjacent late levels differ
// by the factor ℓ^s, the order of the ℓ-torsion of the divisible part, adjacent levels compared by
// abelian_torsion.FixedPowerStep. Then the tower of fixed-point subgroups, and the order of (ℤ/ℓ)^s.

package tate_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GrowthSlopeIsRank — If the fixed points of the ℓ^k-th iterates exhaust the group and have order ℓ^(c + r·k) for all large k, the Tate module is free of rank r.
var GrowthSlopeIsRank = growthSlopeIsRankThm{family.Add(registry.ProofEntry{
	Name: "GrowthSlopeIsRank",
	Key:  "prop_4bf0084c12beb9ef",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀σ:(A → A). ∀l c r k₀:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"group_homomorphism(G, G, σ)",
			"∀x:A. x ∈ G.carrier ⇒ (∃k:num. function_iterate(σ, l ^ k, x) = x)",
			"∀k:num. finite(«fixedPoints»(k))",
			"∀k:num. k₀ ≤ k ⇒ card(«fixedPoints»(k)) = l ^ (c + r * k)",
		},
		Conclusion: "∃e:(num → num → A). " +
			"    indexed_module_basis(adic_integer_ring(l), tate_module(G, l), r, e)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			tower := fixedSubgroupTower(ctx)
			tupleSize := cyclicTuplesSize(ctx)
			primaryPhase := primaryWithFiniteTorsion(ctx, tower)
			latePhase := lateFixedPoints(ctx, tower)
			ratioPhase := adjacentLevelRatio(ctx, tower)
			return ctx.Theorem(headline, func(
				a *Argument,
				G *Expr[GroupOps[A]],
				σ *Arrow[A, A],
				l, c, r, k0 *Expr[Nat],
				prime Fact,
				abelian abelian_group.AbelianGroupFact[on.G],
				hom, exhaust, finite, counts Fact,
			) {
				phase := a.Conjuncts(
					GroupPremises(prime, abelian, hom, exhaust, finite, counts, At(primaryPhase, G, σ, l, c, r, k0)),
					"G is ℓ-primary",
					"its ℓ-torsion is finite")
				primary, finiteTorsion := phase[0], phase[1]
				ellGroup := a.Have(
					"so G is its own ℓ-primary part",
					"G.carrier ⊆ group_primary_part(G, l)",
					BySets(primary, abelian_torsion.GroupPrimaryPartDef.At(G, l), abelian_torsion.GroupTorsionDef))
				structure := a.Conjuncts(
					GroupPremises(prime, abelian, ellGroup, finiteTorsion, FiniteLayerStructure.At(G, l)),
					"the divisible part D is a subgroup",
					"every member of D is the ℓ-th power of a member of D",
					"D has finite index",
					"for some s the ℓ^k-torsion of D is (ℤ/ℓ^k)^s and the Tate module is free of rank s")
				dSub, roots, finiteIndex := structure[0], structure[1], structure[2]
				s, layersAndBasis := a.UnpackAs[Nat](structure[3], "s")
				parts := a.Conjuncts(
					layersAndBasis,
					"the ℓ^k-torsion of D is (ℤ/ℓ^k)^s at every k",
					"the Tate module has a basis of length s")
				layers, basis := parts[0], parts[1]

				// The ℓ-torsion of D has ℓ^s members.
				D := a.TermAs[Set[A]]("group_divisible_part(G,l)")
				first := a.TermAs[Set[A]]("group_divisible_part(G,l)∩group_torsion(G,l)")
				firstGroup := a.TermAs[GroupOps[A]](
					"restrict_group(G,group_divisible_part(G,l)∩group_torsion(G,l))")
				tuples := a.TermAs[GroupOps[Fun[Nat, Nat]]]("cyclic_power_group(l,s)")
				f, iso := a.ObtainAs[Fun[A, Fun[Nat, Nat]]](
					"choose an isomorphism of the ℓ-torsion of D onto (ℤ/ℓ)^s",
					"∃f:(A→num→num). "+
						"    group_isomorphism( "+
						"        restrict_group(G,group_divisible_part(G,l)∩group_torsion(G,l)),cyclic_power_group(l,s),f)",
					By(
						layers.At(a.TermAs[Nat]("1")),
						nat_arith.PowOne.At(l),
						At(group_isomorphism.GroupIsomorphicDef, firstGroup, tuples)))
				order := a.Have(
					"the ℓ-torsion of D has ℓ^s members",
					"card(group_divisible_part(G,l)∩group_torsion(G,l))=l^s",
					By(
						iso,
						group.RestrictGroupDef.At(G, first),
						At(tupleSize, l, s),
						At(group_isomorphism.IsomorphismFiniteCard, firstGroup, tuples, f),
						cardinality.HasSizeDef))

				// From a level u on, the fixed points hold the ℓ²-torsion and meet every coset of D.
				finiteSquare := a.Have(
					"the ℓ²-torsion is finite",
					"finite(group_torsion(G,l^2))",
					By(abelian, finiteTorsion, At(abelian_torsion.FiniteTorsionLayers, G, l, a.TermAs[Nat]("2"))))
				_, late := a.UnpackAs[Nat](
					GroupPremises(
						abelian_group.GroupOn.Read(abelian),
						hom,
						exhaust,
						finiteSquare,
						dSub,
						finiteIndex,
						At(latePhase, G, σ, l, D)),
					"u")

				// Past both u and k₀ the next level has ℓ^s times as many fixed points.
				j, jDef := a.LetAs[Nat]("j", "k₀+u")
				next := a.TermAs[Nat]("suc(j)")
				threshold := a.Have(
					"j and the level after it are past u and k₀",
					"u≤j ∧ u≤suc(j) ∧ k₀≤j ∧ k₀≤suc(j)",
					ByArith(jDef))
				ratio := a.Have(
					"the level after j has ℓ^s times as many fixed points as j",
					"card(«fixedPoints»(suc(j)))=l^s*card(«fixedPoints»(j))",
					By(
						abelian,
						hom,
						primary,
						finite,
						threshold,
						late.At(j),
						late.At(next),
						dSub,
						roots,
						order,
						At(ratioPhase, G, σ, l, s, j, D)))

				// The growth law gives the same ratio ℓ^r, so s = r.
				exponents := a.Have(
					"the two counts are powers of ℓ with these exponents",
					"l^(c+r*suc(j))=l^(s+(c+r*j))",
					By(
						ratio,
						threshold,
						counts.At(j),
						counts.At(next),
						nat_arith.PowAdd.At(l, s, a.TermAs[Nat]("c+r*j"))))
				base := a.Have(
					"ℓ is at least two",
					"2≤l",
					By(prime, nat_prime.PrimeAtLeastTwo.At(l)))
				nextExp := a.TermAs[Nat]("c+r*suc(j)")
				fromDim := a.TermAs[Nat]("s+(c+r*j)")
				equalExponents := a.Have(
					"powers of a base at least two have distinct exponents",
					"c+r*suc(j)=s+(c+r*j)",
					ByArith(
						base,
						exponents,
						nat_order.LessThanPow.At(l, nextExp, fromDim),
						nat_order.LessThanPow.At(l, fromDim, nextExp)))
				slope := a.Have(
					"the step of the exponent is the rank",
					"s=r",
					ByArith(equalExponents, nat_arith.MulSuc.At(r, j)))
				a.Show(
					"the Tate basis has length r",
					By(Normalized, slope, basis))
			})
		}),
	Reading: "The count is exact only from k₀ on; below it nothing is asked but finiteness. The " +
		"slope is the rank and the constant c carries no information about it. At r = 0 the group is " +
		"finite and the Tate module is zero, free on the empty basis. The group has ℓ-power order " +
		"without its being asked: a member lies in the fixed points of some iterate, which increase " +
		"with k and from k₀ on are a finite group of order a power of ℓ. That the fixed points exhaust " +
		"the group cannot be dropped: on the Prüfer group at an odd ℓ every ℓ^k-th iterate of inversion " +
		"is inversion, which fixes only the unit, so the count is constant while the rank is one.",
})}

// PrimaryGrowthSlopeIsRank — if, in an abelian group P with an endomorphism φ, the points of ℓ-power order that
// the (m·ℓ^j)-th iterate of φ fixes number ℓ^(c + r·j) for every j and between them exhaust the ℓ-primary part,
// the ℓ-torsion of P is finite and its Tate module is free of rank r: the m-th iterate σ of φ is an endomorphism
// of the ℓ-primary part whose ℓ^j-th iterate fixes exactly those points, so LinearGrowthFiniteLayer and
// GrowthSlopeIsRank apply there, and restricting P to its ℓ-primary part keeps its ℓ-torsion and its Tate module.
var PrimaryGrowthSlopeIsRank = primaryGrowthSlopeIsRankThm{family.Add(registry.ProofEntry{
	Name: "PrimaryGrowthSlopeIsRank",
	Key:  "prop_6444467dee4f978",
	Build: family.Theorem(Statement{
		Binders: "∀P:group_ops(A). ∀φ:(A → A). ∀l m c r:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(P)",
			"group_homomorphism(P, P, φ)",
			"∀j:num. has_size(«primaryFixed»(m * l ^ j), l ^ (c + r * j))",
			"∀x:A. x ∈ group_primary_part(P, l) ⇒ (∃j:num. function_iterate(φ, m * l ^ j, x) = x)",
		},
		Conclusion: "finite(group_torsion(P, l)) ∧ " +
			"(∃e:(num → num → A). indexed_module_basis(adic_integer_ring(l), tate_module(P, l), r, e))",
		Abbrev: Abbrev{
			// The points of ℓ-power order that the n-th iterate of φ fixes.
			{Name: "primaryFixed", Text: "λn:num. " +
				"    {x:A | x ∈ group_primary_part(P, l) ∧ function_iterate(φ, n, x) = x}"},
		},
	}, func(
		a *Argument,
		P *Expr[GroupOps[A]],
		φ *Arrow[A, A],
		l, m, c, r *Expr[Nat],
		prime Fact,
		abelian abelian_group.AbelianGroupFact[on.P],
		hom, orders, exhaust Fact,
	) {
		part := a.TermAs[Set[A]]("group_primary_part(P, l)")
		G, gDef := a.LetAs[GroupOps[A]]("G", "restrict_group(P, group_primary_part(P, l))")
		σ, σDef := a.LetAs[Fun[A, A]]("σ", "function_iterate(φ, m)")
		primary := a.Have(
			"restricting P to its ℓ-primary part keeps it abelian, and keeps its ℓ-torsion and its Tate module",
			"abelian_group_on(G) ∧ "+
				"group_torsion(G, l) = group_torsion(P, l) ∧ "+
				"tate_module(G, l) = tate_module(P, l)",
			By(gDef, abelian, TateModulePrimaryPart.At(P, l)))
		parts := a.Conjuncts(
			primary,
			"the ℓ-primary part is an abelian group",
			"with the ℓ-torsion of P",
			"and the Tate module of P")
		carrier := a.Have(
			"the carrier of the ℓ-primary group",
			"G.carrier = group_primary_part(P, l)",
			Simp(Fwd(gDef), Fwd(group.RestrictGroupDef)),
			Basic())
		endomorphism := a.Have(
			"the m-th iterate σ of φ is an endomorphism of P",
			"group_homomorphism(P, P, σ)",
			By(σDef, hom, At(group_homomorphism.IterateHom, P, φ, m)))
		restricted := a.Have(
			"σ keeps the ℓ-primary part, so it is an endomorphism of the ℓ-primary group",
			"group_homomorphism(G, G, σ)",
			By(
				gDef,
				endomorphism,
				abelian_torsion.GroupPrimaryPartSubgroup.Read(abelian).At(l),
				abelian_torsion.HomomorphismKeepsPrimaryPart.AsFact().At(P, P, σ, l),
				group_homomorphism.RestrictEndomorphism.At(P, part, σ)))
		fixed := a.Have(
			"the points of the ℓ-primary group the ℓ^j-th iterate "+
				"of σ fixes are those the (m·ℓ^j)-th iterate of φ fixes",
			"∀j:num. «fixedPoints»(j) = «primaryFixed»(m * l ^ j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"σ^(ℓ^j) is φ^(m·ℓ^j), and the ℓ-primary group's carrier is the ℓ-primary part",
					Simp(Fwd(σDef), Fwd(carrier), Fwd(nat_arith.FunctionIterateMul)),
					Refl())
			}))
		all := a.Have(
			"the fixed points of the ℓ^j-th iterates of σ exhaust the ℓ-primary group",
			"∀x:A. x ∈ G.carrier ⇒ (∃j:num. function_iterate(σ, l ^ j, x) = x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				j, fixedAt := b.ObtainAs[Nat](
					"take an iterate of φ along m·ℓ^j that fixes x",
					"∃j:num. function_iterate(φ, m * l ^ j, x) = x",
					By(member, carrier, exhaust.At(x)))
				b.Take(j)
				b.Show(
					"the ℓ^j-th iterate of σ is that iterate of φ",
					By(σDef, fixedAt, nat_arith.FunctionIterateMul.At(φ, m, b.TermAs[Nat]("l ^ j"), x)))
			}))
		size := a.Have(
			"the fixed points at stage j are finite, ℓ^(c + r·j) of them",
			"∀j:num. finite(«fixedPoints»(j)) ∧ card(«fixedPoints»(j)) = l ^ (c + r * j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"read the order of the fixed points of φ^(m·ℓ^j)",
					By(
						fixed.At(j),
						orders.At(j),
						cardinality.HasSizeDef.At(
							b.TermAs[Set[A]]("«primaryFixed»(m * l ^ j)"), b.TermAs[Nat]("l ^ (c + r * j)"))))
			}))
		bounded := a.Have(
			"so their orders satisfy the linear bound",
			"∀j:num. finite(«fixedPoints»(j)) ∧ card(«fixedPoints»(j)) ≤ l ^ (c + r * j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"equality at every stage",
					ByArith(size.At(j)))
			}))
		torsion := a.Have(
			"every point of the ℓ-torsion of the ℓ-primary group is fixed at some stage",
			"∀x:A. x ∈ group_torsion(G, l) ⇒ (∃j:num. function_iterate(σ, l ^ j, x) = x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				killed := b.Assume()
				member := b.Have(
					"the ℓ-torsion lies in the ℓ-primary group",
					"x ∈ G.carrier",
					BySets(killed, abelian_torsion.GroupTorsionDef.At(G, l)))
				b.Show(
					"the stages exhaust the ℓ-primary group",
					By(member, all.At(x)))
			}))
		finiteLayer := a.Have(
			"linear growth of the fixed points makes the ℓ-torsion finite",
			"finite(group_torsion(G, l))",
			By(
				prime,
				parts[0],
				restricted,
				bounded,
				torsion,
				abelian_torsion.LinearGrowthFiniteLayer.At(G, σ, l, c, r)))
		basis := a.Have(
			"the growth slope is the rank of the Tate module of the ℓ-primary group",
			"∃e:(num → num → A). indexed_module_basis(adic_integer_ring(l), tate_module(G, l), r, e)",
			By(prime, parts[0], restricted, all, size, GrowthSlopeIsRank.At(G, σ, l, c, r, a.TermAs[Nat]("0"))))
		a.Show(
			"the ℓ-primary group has the ℓ-torsion and the Tate module of P",
			By(finiteLayer, basis, parts[1], parts[2]))
	}),
})}

// primaryWithFiniteTorsion — when the fixed points of the ℓ^k-th iterates exhaust G and from k₀ on have order
// ℓ^(c + r·k), G is ℓ-primary and its ℓ-torsion is finite: a member is fixed at a late level, whose order is a
// power of ℓ and kills it, and shifting the level by k₀ bounds every fixed subgroup as the finite-layer theorem
// asks.
func primaryWithFiniteTorsion(ctx *Script, tower *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀σ:(A → A). ∀l c r k₀:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"group_homomorphism(G, G, σ)",
			"∀x:A. x ∈ G.carrier ⇒ (∃k:num. function_iterate(σ, l ^ k, x) = x)",
			"∀k:num. finite(«fixedPoints»(k))",
			"∀k:num. k₀ ≤ k ⇒ card(«fixedPoints»(k)) = l ^ (c + r * k)",
		},
		Conclusion: "(∀x:A. x ∈ G.carrier ⇒ (∃n:num. x ∈ group_torsion(G, l ^ n))) ∧ " +
			"finite(group_torsion(G, l))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		σ *Arrow[A, A],
		l, c, r, k0 *Expr[Nat],
		prime Fact,
		abelian abelian_group.AbelianGroupFact[on.G],
		hom, exhaust, finite, counts Fact,
	) {
		laws := a.Conjuncts(
			GroupPremises(hom, At(tower, G, σ, l)),
			"each fixed-point set is a subgroup",
			"the fixed-point sets increase with the level")
		sub, mono := laws[0], laws[1]
		later := a.Have(
			"shifting a level by k₀ keeps it past itself and puts it past k₀",
			"∀k:num. k≤k₀+k ∧ k₀≤k₀+k",
			ByArith())
		shifted := a.Have(
			"the shift adds a fixed amount to the exponent",
			"∀k:num. c+r*(k₀+k)=(c+r*k₀)+r*k",
			ByArith(nat_arith.LeftAddDistrib))
		bounded := a.Have(
			"every fixed-point set is finite of order at most ℓ^((c + r·k₀) + r·k)",
			"∀k:num. finite(«fixedPoints»(k)) ∧ card(«fixedPoints»(k))≤l^((c+r*k₀)+r*k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				next := b.TermAs[Nat]("k₀+k")
				b.Show(
					"it lies in the fixed-point set k₀ levels later",
					By(
						later.At(k),
						mono.At(k, next),
						finite.At(k),
						finite.At(next),
						counts.At(next),
						shifted.At(k),
						cardinality.CardSubset.At(
							b.TermAs[Set[A]]("«fixedPoints»(k)"), b.TermAs[Set[A]]("«fixedPoints»(k₀+k)"))))
			}))
		torsionFixed := a.Have(
			"each point of the ℓ-torsion is fixed by some ℓ^k-th iterate",
			"∀x:A. x∈group_torsion(G,l) ⇒ ∃k:num. function_iterate(σ,l^k,x)=x",
			BySets(exhaust, abelian_torsion.GroupTorsionDef.At(G, l)))
		finiteTorsion := a.Have(
			"the bound makes the ℓ-torsion finite",
			"finite(group_torsion(G,l))",
			By(
				abelian,
				hom,
				prime,
				torsionFixed,
				bounded,
				At(abelian_torsion.LinearGrowthFiniteLayer, G, σ, l, a.TermAs[Nat]("c+r*k₀"), r)))
		kill := a.Have(
			"the order of a fixed-point set kills its members",
			"∀j:num. ∀x:A. x∈«fixedPoints»(j) ⇒ monoid_pow(G.mul,G.one,x,card(«fixedPoints»(j)))=G.one",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				x := b.FixAs[A]("x")
				inside := b.Assume()
				stage := b.TermAs[Set[A]]("«fixedPoints»(j)")
				b.Show(
					"Lagrange in the finite group the fixed-point set is",
					By(
						inside,
						finite.At(j),
						abelian_group.GroupOn.Read(abelian),
						sub.At(j),
						group.SubgroupGroupOn.At(G, stage),
						group.RestrictGroupDef.At(G, stage),
						At(cyclic_group.PowCardIsOne, b.TermAs[GroupOps[A]]("restrict_group(G,«fixedPoints»(j))"), x)))
			}))
		primary := a.Have(
			"every member of G has ℓ-power order",
			"∀x:A. x∈G.carrier ⇒ ∃n:num. x∈group_torsion(G,l^n)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inside := b.Assume()
				k, fixedAtK := b.UnpackAs[Nat](GroupPremises(inside, exhaust.At(x)), "k")
				shift := b.TermAs[Nat]("k₀+k")
				after := b.Have(
					"x is fixed k₀ levels later as well",
					"x∈«fixedPoints»(k₀+k)",
					BySets(inside, fixedAtK, later.At(k), mono.At(k, shift)))
				b.Take(b.TermAs[Nat]("c+r*(k₀+k)"))
				b.Show(
					"the order of that fixed-point set is a power of ℓ and kills x",
					BySets(
						after,
						kill.At(shift, x),
						counts.At(shift),
						later.At(k),
						abelian_torsion.GroupTorsionDef.At(G, b.TermAs[Nat]("l^(c+r*(k₀+k))"))))
			}))
		a.Show(
			"G is ℓ-primary and its ℓ-torsion is finite",
			By(primary, finiteTorsion))
	})
}

// lateFixedPoints — from some level on the fixed points of the ℓ^k-th iterates hold the ℓ²-torsion and meet
// every coset of a subgroup D of finite index: they increase with the level and exhaust G, so the finite
// ℓ²-torsion and the finitely many cosets of D are each captured from some level on.
func lateFixedPoints(ctx *Script, tower *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀σ:(A → A). ∀l:num. ∀D:set(A).",
		Hypotheses: []string{
			"group_on(G)",
			"group_homomorphism(G, G, σ)",
			"∀x:A. x ∈ G.carrier ⇒ (∃k:num. function_iterate(σ, l ^ k, x) = x)",
			"finite(group_torsion(G, l ^ 2))",
			"subgroup(G, D)",
			"finite(left_cosets(G.mul, G.carrier, D))",
		},
		Conclusion: "∃u:num. ∀n:num. " +
			"    u ≤ n ⇒ " +
			"    group_torsion(G, l ^ 2) ⊆ «fixedPoints»(n) ∧ " +
			"    image(coset_map(G.mul, D), «fixedPoints»(n)) = image(coset_map(G.mul, D), G.carrier)",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		σ *Arrow[A, A],
		l *Expr[Nat],
		D *Expr[Set[A]],
		grp, hom, exhaust, finiteSquare, dSub, finiteIndex Fact,
	) {
		mono := a.Conjuncts(
			GroupPremises(hom, At(tower, G, σ, l)),
			"each fixed-point set is a subgroup",
			"the fixed-point sets increase with the level")[1]
		cosetMap := a.TermAs[Fun[A, Set[A]]]("coset_map(G.mul,D)")
		squareCovered := a.Have(
			"every point of the ℓ²-torsion is fixed at some level",
			"∀z:A. z∈group_torsion(G,l^2) ⇒ ∃n:num. z∈«fixedPoints»(n)",
			BySets(exhaust, abelian_torsion.GroupTorsionDef.At(G, a.TermAs[Nat]("l^2"))))
		_, squareLate := a.ObtainAs[Nat](
			"the finite ℓ²-torsion is fixed from some level u on",
			"∃u:num. ∀n:num. u≤n ⇒ group_torsion(G,l^2)⊆«fixedPoints»(n)",
			By(
				finiteSquare,
				squareCovered,
				mono,
				finite_set.FiniteSubsetIncreasingUnion.At(
					a.TermAs[Fun[Nat, Set[A]]]("«fixedPoints»"), a.TermAs[Set[A]]("group_torsion(G,l^2)"))))
		finiteQuotient := a.Have(
			"G has finitely many cosets of D",
			"finite(image(coset_map(G.mul,D),G.carrier))",
			By(
				Normalized,
				finiteIndex,
				grp,
				dSub,
				At(group.SubgroupSubset, G, D),
				At(quotient_group.LeftCosetsImage, G, D)))
		cosetsMet := a.Have(
			"every coset of D is met at some level",
			Statement{
				Binders:    "∀z:set(A).",
				Hypotheses: []string{"z ∈ image(coset_map(G.mul, D), G.carrier)"},
				Conclusion: "∃n:num. z ∈ image(coset_map(G.mul, D), «fixedPoints»(n))",
			},
			BySets(exhaust))
		cosetsIncrease := a.Have(
			"the cosets met increase with the level",
			Statement{
				Binders:    "∀m n:num.",
				Hypotheses: []string{"m ≤ n"},
				Conclusion: "image(coset_map(G.mul, D), «fixedPoints»(m)) ⊆ " +
					"image(coset_map(G.mul, D), «fixedPoints»(n))",
			},
			BySets(mono))
		_, cosetsLate := a.ObtainAs[Nat](
			"the finitely many cosets are all met from some level v on",
			"∃v:num. ∀n:num. "+
				"    v≤n ⇒ image(coset_map(G.mul,D),G.carrier)⊆image(coset_map(G.mul,D),«fixedPoints»(n))",
			By(
				finiteQuotient,
				cosetsMet,
				cosetsIncrease,
				finite_set.FiniteSubsetIncreasingUnion.At(
					a.TermAs[Fun[Nat, Set[Set[A]]]]("λn:num. image(coset_map(G.mul,D),«fixedPoints»(n))"),
					a.TermAs[Set[Set[A]]]("image(coset_map(G.mul,D),G.carrier)"))))
		a.Take(a.TermAs[Nat]("u+v"))
		n := a.FixAs[Nat]("n")
		late := a.Assume()
		past := a.Have(
			"n is past u and past v",
			"u≤n ∧ v≤n",
			ByArith(late))
		stage := a.TermAs[Set[A]]("«fixedPoints»(n)")
		inG := a.Have(
			"the fixed points lie in G",
			"«fixedPoints»(n)⊆G.carrier",
			BySets())
		within := a.Have(
			"so the cosets they meet are cosets of G",
			"image(coset_map(G.mul,D),«fixedPoints»(n))⊆image(coset_map(G.mul,D),G.carrier)",
			By(inG, set_image.ImageSubset.At(cosetMap, stage, a.TermAs[Set[A]]("G.carrier"))))
		a.Show(
			"at n the ℓ²-torsion is fixed and the cosets met are all the cosets of D",
			By(
				past,
				squareLate.At(n),
				cosetsLate.At(n),
				within,
				set_order.SubsetAntisym.At(
					a.TermAs[Set[Set[A]]]("image(coset_map(G.mul,D),«fixedPoints»(n))"),
					a.TermAs[Set[Set[A]]]("image(coset_map(G.mul,D),G.carrier)"))))
	})
}

// adjacentLevelRatio — at a level j whose fixed points hold the ℓ²-torsion, where both j and the level after it
// meet every coset of the divisible part D, the next level has ℓ^s times as many fixed points, ℓ^s the order of
// the ℓ-torsion of D: the ℓ-th power carries the next level's points of D onto those of level j with kernel
// the ℓ-torsion of D, and the two levels meet the same cosets.
func adjacentLevelRatio(ctx *Script, tower *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀σ:(A → A). ∀l s j:num. ∀D:set(A).",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"group_homomorphism(G, G, σ)",
			"∀x:A. x ∈ G.carrier ⇒ (∃n:num. x ∈ group_torsion(G, l ^ n))",
			"∀k:num. finite(«fixedPoints»(k))",
			"group_torsion(G, l ^ 2) ⊆ «fixedPoints»(j)",
			"image(coset_map(G.mul, D), «fixedPoints»(j)) = image(coset_map(G.mul, D), G.carrier)",
			"image(coset_map(G.mul, D), «fixedPoints»(suc(j))) = image(coset_map(G.mul, D), G.carrier)",
			"subgroup(G, D)",
			"∀x:A. x ∈ D ⇒ (∃y:A. y ∈ D ∧ monoid_pow(G.mul, G.one, y, l) = x)",
			"card(D ∩ group_torsion(G, l)) = l ^ s",
		},
		Conclusion: "card(«fixedPoints»(suc(j))) = l ^ s * card(«fixedPoints»(j))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		σ *Arrow[A, A],
		l, s, j *Expr[Nat],
		D *Expr[Set[A]],
		abelian abelian_group.AbelianGroupFact[on.G],
		hom, primary, finite, squareFixed, lowerCosets, upperCosets, dSub, roots, order Fact,
	) {
		grp := abelian_group.GroupOn.Read(abelian)
		laws := a.Conjuncts(
			GroupPremises(hom, At(tower, G, σ, l)),
			"each fixed-point set is a subgroup",
			"the fixed-point sets increase with the level")
		sub, mono := laws[0], laws[1]
		next := a.TermAs[Nat]("suc(j)")
		upper := a.TermAs[Set[A]]("«fixedPoints»(suc(j))")
		dInG := a.Have(
			"D lies in G",
			"D⊆G.carrier",
			By(dSub, At(group.SubgroupSubset, G, D)))

		// Each level is counted through the cosets of D it meets.
		sameCoset := a.Have(
			"two members of G lie in one coset of D exactly when their quotient lies in D",
			Statement{
				Binders:    "∀x y:A.",
				Hypotheses: []string{"x ∈ G.carrier", "y ∈ G.carrier"},
				Conclusion: "coset_map(G.mul, D, x) = coset_map(G.mul, D, y) ⇔ G.mul(G.inv(x), y) ∈ D",
			},
			By(grp, dSub, At(group.LeftCosetEqOn, G), group.CosetMapDef))
		cosetCount := a.Have(
			"a fixed-point set has as many members as its points in D times the cosets of D it meets",
			"∀n:num. "+
				"    card(«fixedPoints»(n))=card(«fixedPoints»(n)∩D)*card( "+
				"        image(coset_map(G.mul,D),«fixedPoints»(n)))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				stage := b.TermAs[Set[A]]("«fixedPoints»(n)")
				meet := b.TermAs[Set[A]]("«fixedPoints»(n)∩D")
				meetSub := b.Have(
					"the fixed points in D form a subgroup",
					"subgroup(G,«fixedPoints»(n)∩D)",
					By(sub.At(n), dSub, group_isomorphism.SubgroupInter.At(G, stage, D)))
				within := b.Have(
					"the fixed points in D are fixed points",
					"«fixedPoints»(n)∩D ⊆ «fixedPoints»(n)",
					BySets())
				quotients := b.Have(
					"the quotient of two fixed points is a fixed point",
					"∀x y:A. x∈«fixedPoints»(n) ∧ y∈«fixedPoints»(n) ⇒ G.mul(G.inv(x),y)∈«fixedPoints»(n)",
					By(sub.At(n), At(group.SubgroupInv.Inst[A](), G, stage), At(group.SubgroupMul.Inst[A](), G, stage)))
				fibres := b.Have(
					"two fixed points share a coset of D exactly when their quotient is a fixed point in D",
					Statement{
						Binders:    "∀x y:A.",
						Hypotheses: []string{"x ∈ «fixedPoints»(n)", "y ∈ «fixedPoints»(n)"},
						Conclusion: "coset_map(G.mul, D, x) = coset_map(G.mul, D, y) ⇔ " +
							"G.mul(G.inv(x), y) ∈ «fixedPoints»(n) ∩ D",
					},
					BySets(sameCoset, quotients))
				b.Show(
					"Lagrange counts the fixed points by the cosets of the fixed points in D",
					By(
						sub.At(n),
						meetSub,
						within,
						finite.At(n),
						fibres,
						finite_group.LagrangeCosetFibres.Read(grp).At(
							meet, stage, b.TermAs[Fun[A, Set[A]]]("coset_map(G.mul,D)"))))
			}))

		// The ℓ-th power pulls the fixed points of level j back to those of the next level.
		pullBack := a.Have(
			"x is fixed at the next level exactly when its ℓ-th power is fixed at level j",
			"∀x:A. x∈G.carrier ⇒ (x∈«fixedPoints»(suc(j)) ⇔ monoid_pow(G.mul,G.one,x,l)∈«fixedPoints»(j))",
			Derive(func(b *Argument) {
				T, tDef := b.LetAs[Fun[A, A]]("T", "function_iterate(σ,l^j)")
				tHom := b.Have(
					"the ℓ^j-th iterate T is an endomorphism",
					"group_homomorphism(G,G,T)",
					By(Normalized, tDef, hom, At(group_homomorphism.IterateHom, G, σ, b.TermAs[Nat]("l^j"))))
				tFix := b.Have(
					"T fixes the ℓ²-torsion",
					"∀x:A. x∈group_torsion(G,l^2) ⇒ T(x)=x",
					BySets(squareFixed))
				stepFix := b.Have(
					"x is fixed by ℓ steps of T exactly when T fixes its ℓ-th power",
					Statement{
						Binders: "∀x:A.",
						Hypotheses: []string{
							"x ∈ G.carrier",
						},
						Conclusion: "function_iterate(T, l, x) = x ⇔ " +
							"T(monoid_pow(G.mul, G.one, x, l)) = monoid_pow(G.mul, G.one, x, l)",
					},
					Derive(func(d *Argument) {
						x := d.FixAs[A]("x")
						xIn := d.Assume()
						increment := d.TermAs[A]("«difference»(G,T,x)")
						incrementIn := d.Have(
							"the increment x⁻¹T(x) lies in G",
							"«difference»(G,T,x)∈G.carrier",
							By(
								grp,
								xIn,
								tHom,
								At(group_homomorphism.MapIn, G, G, T, x),
								At(group.InvIn, G, x),
								At(group.MulIn, G, d.TermAs[A]("G.inv(x)"), d.TermAs[A]("T(x)"))))
						d.Show(
							"the increment has ℓ-power order, so the fixed-power step applies at T",
							By(
								abelian,
								tHom,
								tFix,
								xIn,
								incrementIn,
								primary.At(increment),
								At(abelian_torsion.FixedPowerStep, G, T, l, x)))
					}))
				nextExponent := b.Have(
					"the next level's exponent is ℓ times this one's",
					"l^suc(j)=l^j*l",
					By(Normalized, nat_arith.NatPow, nat_arith.MulSym.At(l, b.TermAs[Nat]("l^j"))))
				nextIterate := b.Have(
					"ℓ steps of T are the next level's iterate",
					"∀x:A. function_iterate(T,l,x)=function_iterate(σ,l^suc(j),x)",
					By(Normalized, tDef, nextExponent, At(nat_arith.FunctionIterateMul, σ, b.TermAs[Nat]("l^j"), l)))
				b.Show(
					"x is fixed by ℓ steps of T exactly when T fixes its ℓ-th power",
					BySets(tDef, stepFix, nextIterate, group.PowIn.Read(grp)))
			}))

		// On D the ℓ-th power is onto level j with kernel the ℓ-torsion of D.
		powersInD := a.Have(
			"an ℓ-th power of a member of D lies in D",
			"∀x:A. x∈D ⇒ monoid_pow(G.mul,G.one,x,l)∈D",
			By(
				grp,
				dSub,
				group.SubgroupGroupOn.At(G, D),
				group.RestrictGroupDef.At(G, D),
				At(group.PowIn, a.TermAs[GroupOps[A]]("restrict_group(G,D)"))))
		onto := a.Have(
			"the ℓ-th power carries the next level's points of D onto those of level j",
			"image(λx:A. monoid_pow(G.mul,G.one,x,l),«fixedPoints»(suc(j))∩D)=«fixedPoints»(j)∩D",
			BySets(powersInD, roots, dInG, pullBack))
		power := a.TermAs[Fun[A, A]]("λx:A. monoid_pow(G.mul,G.one,x,l)")
		torsionSub := a.Have(
			"the ℓ-torsion is a subgroup, the kernel of the ℓ-th power",
			"subgroup(G,group_torsion(G,l))",
			By(abelian_torsion.GroupTorsionSubgroup.Read(abelian).At(l)))
		upperD := a.TermAs[Set[A]]("«fixedPoints»(suc(j))∩D")
		upperDSub := a.Have(
			"the next level's points of D form a subgroup",
			"subgroup(G,«fixedPoints»(suc(j))∩D)",
			By(dSub, sub.At(next), group_isomorphism.SubgroupInter.At(G, upper, D)))
		torsion := a.TermAs[Set[A]]("group_torsion(G,l)")
		upperTorsion := a.TermAs[Set[A]]("(«fixedPoints»(suc(j))∩D)∩group_torsion(G,l)")
		upperTorsionSub := a.Have(
			"so do its ℓ-torsion points",
			"subgroup(G,(«fixedPoints»(suc(j))∩D)∩group_torsion(G,l))",
			By(upperDSub, torsionSub, group_isomorphism.SubgroupInter.At(G, upperD, torsion)))
		upperWithin := a.Have(
			"the ℓ-torsion points of the next level's points of D are among them",
			"(«fixedPoints»(suc(j))∩D)∩group_torsion(G,l) ⊆ «fixedPoints»(suc(j))∩D",
			BySets())
		upperQuotients := a.Have(
			"the quotient of two of the next level's points of D is again one",
			Statement{
				Binders:    "∀x y:A.",
				Hypotheses: []string{"x ∈ «fixedPoints»(suc(j)) ∩ D", "y ∈ «fixedPoints»(suc(j)) ∩ D"},
				Conclusion: "G.mul(G.inv(x), y) ∈ «fixedPoints»(suc(j)) ∩ D",
			},
			By(
				upperDSub,
				At(group.SubgroupInv.Inst[A](), G, upperD),
				At(group.SubgroupMul.Inst[A](), G, upperD)))
		samePower := a.Have(
			"two points of D at the next level have one ℓ-th power exactly "+
				"when their quotient is an ℓ-torsion point of D at the next level",
			Statement{
				Binders:    "∀x y:A.",
				Hypotheses: []string{"x ∈ «fixedPoints»(suc(j)) ∩ D", "y ∈ «fixedPoints»(suc(j)) ∩ D"},
				Conclusion: "monoid_pow(G.mul, G.one, x, l) = monoid_pow(G.mul, G.one, y, l) ⇔ " +
					"G.mul(G.inv(x), y) ∈ («fixedPoints»(suc(j)) ∩ D) ∩ group_torsion(G, l)",
			},
			BySets(
				group_homomorphism.PowerHomomorphism.Read(abelian).At(l),
				abelian_torsion.GroupTorsionKernel.At(G, l),
				dInG,
				upperQuotients,
				At(group_homomorphism.EqIffInKernel, G, G, power)))
		upperDFinite := a.Have(
			"the next level's points of D are finitely many",
			"finite(«fixedPoints»(suc(j))∩D)",
			By(finite.At(next), finite_set.FiniteInter.At(upper, D)))
		torsionInSquare := a.Have(
			"the ℓ-torsion lies in the ℓ²-torsion",
			"group_torsion(G,l)⊆group_torsion(G,l^2)",
			By(
				grp,
				nat_arith.PowTwo.At(l),
				nat_divides.DividesOwnMultiple.At(l, l),
				abelian_torsion.TorsionLayerInclusion.At(G, l, a.TermAs[Nat]("l^2"))))
		climbs := a.Have(
			"the fixed points of level j stay fixed at the next level",
			"«fixedPoints»(j)⊆«fixedPoints»(suc(j))",
			ByArith(mono.At(j, next)))
		torsionHeld := a.Have(
			"the next level holds the ℓ-torsion of D",
			"(«fixedPoints»(suc(j))∩D)∩group_torsion(G,l)=D∩group_torsion(G,l)",
			BySets(torsionInSquare, squareFixed, climbs))
		kernelCount := a.Have(
			"the next level's points of D number its ℓ-torsion times their ℓ-th powers",
			"card(«fixedPoints»(suc(j))∩D)=card((«fixedPoints»(suc(j))∩D)∩group_torsion(G,l))*card( "+
				"    image(λx:A. monoid_pow(G.mul,G.one,x,l),«fixedPoints»(suc(j))∩D))",
			By(
				upperDSub,
				upperTorsionSub,
				upperWithin,
				upperDFinite,
				samePower,
				finite_group.LagrangeCosetFibres.Read(grp).At(upperTorsion, upperD, power)))
		divisibleRatio := a.Have(
			"so the next level has ℓ^s times as many points of D as level j",
			"card(«fixedPoints»(suc(j))∩D)=l^s*card(«fixedPoints»(j)∩D)",
			By(kernelCount, torsionHeld, order, onto))

		// Both levels meet every coset of D.
		lowerCount := a.Have(
			"level j has as many fixed points as its points of D times all the cosets of D",
			"card(«fixedPoints»(j))=card(«fixedPoints»(j)∩D)*card(image(coset_map(G.mul,D),G.carrier))",
			By(lowerCosets, cosetCount.At(j)))
		upperCount := a.Have(
			"and so has the next level",
			"card(«fixedPoints»(suc(j)))=card(«fixedPoints»(suc(j))∩D)*card( "+
				"    image(coset_map(G.mul,D),G.carrier))",
			By(upperCosets, cosetCount.At(next)))
		a.Show(
			"the two counts share the number of cosets",
			By(
				lowerCount,
				upperCount,
				divisibleRatio,
				nat_arith.MulAssoc.At(
					a.TermAs[Nat]("l^s"),
					a.TermAs[Nat]("card(«fixedPoints»(j)∩D)"),
					a.TermAs[Nat]("card(image(coset_map(G.mul,D),G.carrier))"))))
	})
}

// fixedSubgroupTower identifies all fixed layers as subgroups and orders them by their iterate index.
func fixedSubgroupTower(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀σ:(A → A). ∀l:num.", Hypotheses: []string{"group_homomorphism(G,G,σ)"},
		Conclusion: "(∀k:num. subgroup(G,«fixedPoints»(k))) ∧ " +
			"(∀k j:num. k≤j ⇒ «fixedPoints»(k)⊆«fixedPoints»(j))",
	}, func(a *Argument, G *Expr[GroupOps[A]], σ *Arrow[A, A], l *Expr[Nat], hom Fact) {
		grp := a.Have(
			"the endomorphism acts on a group",
			"group_on(G)",
			By(hom, group_homomorphism.GroupHomomorphism.At(G, G, σ)))
		powers := a.Have(
			"each prime-power iterate is an endomorphism",
			"∀k:num. group_homomorphism(G,G,function_iterate(σ,l^k))",
			By(hom, At(Inst(group_homomorphism.IterateHom, TypeBinder.BindA[A]()), G, σ)))
		fixed := a.Have(
			"the fixed points of an endomorphism form a subgroup",
			"∀F:(A→A). group_homomorphism(G,G,F) ⇒ subgroup(G,{x:A | x∈G.carrier ∧ F(x)=x})",
			Derive(func(q *Argument) {
				F := q.FixAs[Fun[A, A]]("F")
				hh := q.Assume()
				q.Show(
					"identity, products and inverses are preserved",
					Simp(Fwd(group.SubgroupDef)),
					BySets(
						grp,
						hh,
						At(group.OneIn.Inst[A](), G),
						At(group.MulIn.Inst[A](), G),
						At(group.InvIn.Inst[A](), G),
						At(group_homomorphism.MapOne.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), G, G, F),
						At(group_homomorphism.MapMul.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), G, G, F),
						At(group_homomorphism.MapInv.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), G, G, F)))
			}))
		sub := a.Have(
			"each layer is such a fixed subgroup",
			"∀k:num. subgroup(G,«fixedPoints»(k))",
			By(fixed, powers))
		multiple := a.Have(
			"a point fixed at one index remains fixed at each multiple",
			"∀a b:num. ∀x:A. function_iterate(σ,a,x)=x ⇒ function_iterate(σ,a*b,x)=x",
			Derive(func(q *Argument) {
				m := q.FixAs[Nat]("a")
				n := q.FixAs[Nat]("b")
				x := q.FixAs[A]("x")
				q.Show(
					"b blocks of the a-th iterate fix x",
					By(
						Normalized,
						At(nat_arith.FunctionIterateMul, σ, m, n, x),
						At(nat_arith.FunctionIterateFixedPoint, q.TermAs[Fun[A, A]]("function_iterate(σ,a)"), x, n)))
			}))
		chain := a.Have(
			"the fixed subgroups increase with the level",
			"∀k j:num. k ≤ j ⇒ «fixedPoints»(k) ⊆ «fixedPoints»(j)",
			Derive(func(q *Argument) {
				k := q.FixAs[Nat]("k")
				j := q.FixAs[Nat]("j")
				q.Show(
					"ℓ^j is a multiple of ℓ^k",
					BySets(
						nat_monus.MulPowSub.At(l, k, j),
						multiple.At(q.TermAs[Nat]("l^k"), q.TermAs[Nat]("l^(j-k)"))))
			}))
		a.Show(
			"the subgroups form an increasing tower",
			By(sub, chain))
	})
}

// cyclicTuplesSize — (ℤ/ℓ)^s has ℓ^s members: its carrier is the set of maps from the first s indices into the
// residues below ℓ that vanish beyond them, and such a map chooses its s values independently.
func cyclicTuplesSize(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀l s:num. has_size(cyclic_power_group(l,s).carrier,l^s)", func(
		a *Argument,
		l, s *Expr[Nat],
	) {
		shape := a.Have(
			"the carrier is the maps from the first s indices into the residues below ℓ, zero elsewhere",
			"cyclic_power_group(l,s).carrier={h:(num→num) | "+
				"    (∀i:num. i∈{i:num | i<s} ⇒ h(i)∈{v:num | v<l}) ∧ (∀i:num. i∉{i:num | i<s} ⇒ h(i)=0)}",
			Simp(
				Fwd(abelian_torsion.CyclicPowerGroupDef),
				Fwd(group.GroupCarrierDef),
				Rev(nat_order.NotLessThan)),
			BySets())
		a.Show(
			"the residue at each active coordinate is chosen independently",
			By(
				shape,
				num_segment.HasSizeBelowStrict,
				cardinality.HasSizeFunspace.At(
					a.TermAs[Set[Nat]]("{i:num | i<s}"),
					a.TermAs[Set[Nat]]("{v:num | v<l}"),
					s,
					l,
					a.TermAs[Nat]("0"))))
	})
}
