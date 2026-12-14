// primary_fixed_points.go — the fixed points of ℓ-power order of the
// iterates of an endomorphism of an abelian group. At a level with finitely
// many fixed points they make up the Sylow ℓ-subgroup of the fixed points, so
// they number the ℓ-part of the count (PrimaryFixedPointCount); when the
// valuations of the counts grow by d along the levels u·m·ℓ^j, u prime to ℓ,
// they number ℓ^(c + d·j) along the levels m·ℓ^j and exhaust the ℓ-primary
// part (PrimaryFixedPointTower).

package sylow

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimaryFixedPointCount — for an endomorphism φ of an abelian group, a prime
// ℓ and a level r at which the r-th iterate of φ has finitely many fixed
// points, the points of ℓ-power order the r-th iterate fixes number ℓ to the
// valuation at ℓ of the number of its fixed points: those fixed points form a
// finite abelian subgroup, whose points of ℓ-power order make up its
// ℓ-primary part, the Sylow ℓ-subgroup.
var PrimaryFixedPointCount = primaryFixedPointCountThm{family.Add(registry.ProofEntry{
	Name: "PrimaryFixedPointCount",
	Key:  "prop_8826d56ae257862d",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀φ:(A → A). ∀l r:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"group_homomorphism(G, G, φ)",
			"finite(«fixedAt»(r))",
		},
		Conclusion: "has_size(«primaryFixed»(r), l ^ nat_multiplicity(l, card(«fixedAt»(r))))",
		Abbrev: Abbrev{
			// The points of G the r-th iterate of φ fixes.
			{Name: "fixedAt", Text: "λr:num. {x:A | x ∈ G.carrier ∧ function_iterate(φ, r, x) = x}"},
			// The points of ℓ-power order the n-th iterate of φ fixes.
			{Name: "primaryFixed", Text: "λn:num. " +
				"    {x:A | x ∈ group_primary_part(G, l) ∧ function_iterate(φ, n, x) = x}"},
		},
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		φ *Arrow[A, A],
		l, r *Expr[Nat],
		prime Fact,
		abelian abelian_group.AbelianGroupFact[on.G],
		hom, finiteFixed Fact,
	) {
		F, fDef := a.LetAs[GroupOps[A]]("F", "restrict_group(G, «fixedAt»(r))")
		fixed := a.TermAs[Set[A]]("«fixedAt»(r)")
		D := a.TermAs[Set[A]]("group_primary_part(F, l)")
		E := a.TermAs[Set[A]]("F.carrier")
		ψ := a.TermAs[Fun[A, A]]("function_iterate(φ, r)")
		grp := abelian_group.GroupOn.Read(abelian)
		subgroup := a.Have(
			"the fixed points form a subgroup: an endomorphism fixes "+
				"the unit and the products and inverses of its fixed points",
			"subgroup(G, «fixedAt»(r))",
			Simp(Fwd(group.SubgroupDef)),
			BySets(
				hom,
				group_homomorphism.IterateHom.At(G, φ, r),
				group_homomorphism.MapOne.At(G, G, ψ),
				At(group_homomorphism.MapMul, G, G, ψ),
				At(group_homomorphism.MapInv, G, G, ψ),
				group.OneIn.Read(grp),
				group.MulIn.Read(grp),
				group.InvIn.Read(grp)))
		carrier := a.Have(
			"the fixed-point group's carrier is the set of fixed points",
			"F.carrier = «fixedAt»(r)",
			Simp(Fwd(fDef), Fwd(group.RestrictGroupDef)),
			Basic())
		fixedGroup := a.Have(
			"the fixed points form a finite abelian group",
			"abelian_group_on(F) ∧ finite(F.carrier)",
			By(fDef, carrier, finiteFixed, subgroup, abelian_group.SubgroupAbelian.Read(abelian).At(fixed)))
		primaryPart := a.Have(
			"its points of ℓ-power order are the fixed points of ℓ-power order",
			"group_primary_part(F, l) = «primaryFixed»(r)",
			Simp(Fwd(fDef), Fwd(abelian_torsion.GroupPrimaryPartDef), Fwd(group.RestrictGroupDef)),
			BySets())
		grpF := a.Have(
			"the fixed-point group is a group",
			"group_on(F)",
			By(fixedGroup, abelian_group.GroupOn))
		partSubgroup := a.Have(
			"its ℓ-primary part is a subgroup",
			"subgroup(F, group_primary_part(F, l))",
			By(fixedGroup, abelian_torsion.GroupPrimaryPartSubgroup.At(F, l)))
		order := a.Have(
			"the ℓ-primary part is the Sylow subgroup, of order the ℓ-part of the number of fixed points",
			"card(group_primary_part(F, l)) = l ^ nat_multiplicity(l, card(«fixedAt»(r)))",
			By(
				prime,
				fixedGroup,
				carrier,
				partSubgroup,
				nat_prime.PrimeAtLeastTwo.At(l),
				AbelianPrimaryPartSylow.At(F, l),
				SylowOrder.Read(grpF).At(l, D)))
		finitePart := a.Have(
			"a subgroup of the finite fixed-point group is finite",
			"finite(group_primary_part(F, l))",
			By(fixedGroup, group.SubgroupSubset.Read(partSubgroup), finite_set.FiniteSubset.At(D, E)))
		a.Show(
			"so the fixed points of ℓ-power order are as many as the ℓ-part of the number of fixed points",
			By(primaryPart, order, finitePart, cardinality.HasSizeDef))
	}),
})}

// PrimaryFixedPointTower — let φ be an endomorphism of an abelian group and ℓ
// a prime, each point of ℓ-power order fixed by some positive iterate of φ and
// each positive iterate fixing finitely many points. If m > 0 and c are such
// that, for every j and every u prime to ℓ, the number of points the
// (u·m·ℓ^j)-th iterate fixes has valuation c + d·j at ℓ, then the points of
// ℓ-power order the (m·ℓ^j)-th iterate fixes number ℓ^(c + d·j), and every
// point of ℓ-power order is fixed by one of these iterates. At a level r the
// fixed points of ℓ-power order number ℓ to the valuation of the number of
// fixed points (PrimaryFixedPointCount), so ℓ^(c + d·j) at u·m·ℓ^j, and
// those at u·m·ℓ^j, which hold those at m·ℓ^j, are no more. A point of
// ℓ-power order is fixed at some level r, so it is fixed at r·m = u·m·ℓ^j
// with u the part of r prime to ℓ, hence at m·ℓ^j.
var PrimaryFixedPointTower = primaryFixedPointTowerThm{family.Add(registry.ProofEntry{
	Name: "PrimaryFixedPointTower",
	Key:  "prop_a06fd85ba38b2adb",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀φ:(A → A). ∀d l m c:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"group_homomorphism(G, G, φ)",
			"∀x:A. x ∈ group_primary_part(G, l) ⇒ (∃r:num. 0 < r ∧ function_iterate(φ, r, x) = x)",
			"∀r:num. 0 < r ⇒ finite(«fixedAt»(r))",
			"0 < m",
			"∀j u:num. 0 < u ∧ ¬(l ∣ u) ⇒ nat_multiplicity(l, card(«fixedAt»(u * m * l ^ j))) = c + d * j",
		},
		Conclusion: "(∀j:num. has_size(«primaryFixed»(m * l ^ j), l ^ (c + d * j))) ∧ " +
			"(∀x:A. x ∈ group_primary_part(G, l) ⇒ (∃j:num. function_iterate(φ, m * l ^ j, x) = x))",
		Abbrev: Abbrev{
			// The points of G the r-th iterate of φ fixes.
			{Name: "fixedAt", Text: "λr:num. {x:A | x ∈ G.carrier ∧ function_iterate(φ, r, x) = x}"},
			// The points of ℓ-power order the n-th iterate of φ fixes.
			{Name: "primaryFixed", Text: "λn:num. " +
				"    {x:A | x ∈ group_primary_part(G, l) ∧ function_iterate(φ, n, x) = x}"},
		},
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		φ *Arrow[A, A],
		d, l, m, c *Expr[Nat],
		prime Fact,
		abelian abelian_group.AbelianGroupFact[on.G],
		hom, recurrent, finite, positive, growth Fact,
	) {
		sizes := a.Have(
			"the points of ℓ-power order the r-th iterate of φ fixes "+
				"number ℓ to the valuation of the number of its fixed points",
			"∀r:num. 0 < r ⇒ has_size(«primaryFixed»(r), l ^ nat_multiplicity(l, card(«fixedAt»(r))))",
			By(prime, abelian, hom, finite, At(PrimaryFixedPointCount, G, φ, l)))
		period := a.Have(
			"a point the k-th iterate of φ fixes, the iterate at every multiple of k fixes",
			"∀k n:num. ∀x:A. function_iterate(φ, k, x) = x ⇒ function_iterate(φ, k * n, x) = x",
			By(nat_arith.FunctionIterateMul, nat_arith.FunctionIterateFixedPoint))
		two := a.Have(
			"a prime is at least two",
			"2 ≤ l",
			By(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		counts := a.Have(
			"the fixed points of ℓ-power order are as many at every level u·m·ℓ^j, u prime to ℓ",
			"∀j u:num. 0 < u ∧ ¬(l ∣ u) ⇒ has_size(«primaryFixed»(u * m * l ^ j), l ^ (c + d * j))",
			Derive(func(b *Argument) {
				j, u := b.FixAs[Nat]("j"), b.FixAs[Nat]("u")
				qualifies := b.Assume()
				level := b.Have(
					"this level is positive",
					"0 < u * m * l ^ j",
					ByArith(qualifies, positive, two))
				b.Show(
					"there they number ℓ to the valuation c + d·j",
					By(qualifies, level, sizes.At(b.TermAs[Nat]("u * m * l ^ j")), growth.At(j, u)))
			}))
		orders := a.Have(
			"the orders along the tower grow with slope d",
			"∀j:num. has_size(«primaryFixed»(m * l ^ j), l ^ (c + d * j))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"at u = 1, which is prime to ℓ",
					ByArith(
						two,
						nat_divides.DividesOne.At(l),
						counts.At(j, b.TermAs[Nat]("1")),
						nat_arith.OneMul.At(m)))
			}))
		multiple := a.Have(
			"fixed points of ℓ-power order remain fixed at multiples of the level",
			"∀k n:num. ∀x:A. x ∈ «primaryFixed»(k) ⇒ x ∈ «primaryFixed»(k * n)",
			Derive(func(b *Argument) {
				k, n := b.FixAs[Nat]("k"), b.FixAs[Nat]("n")
				x := b.FixAs[A]("x")
				f := b.Assume()
				b.Show(
					"the (k·n)-th iterate of φ fixes what its k-th iterate fixes",
					By(f, period.At(k, n, x)))
			}))
		stable := a.Have(
			"a multiplier prime to ℓ adds no fixed point of ℓ-power order",
			"∀j u:num. 0 < u ∧ ¬(l ∣ u) ⇒ «primaryFixed»(u * m * l ^ j) = «primaryFixed»(m * l ^ j)",
			Derive(func(b *Argument) {
				j, u := b.FixAs[Nat]("j"), b.FixAs[Nat]("u")
				qualifies := b.Assume()
				reorder := b.Have(
					"the level m·ℓ^j taken u times is u·m·ℓ^j",
					"m * l ^ j * u = u * m * l ^ j",
					ByArith())
				included := b.Have(
					"the smaller level's fixed points lie in the larger one's",
					"«primaryFixed»(m * l ^ j) ⊆ «primaryFixed»(u * m * l ^ j)",
					BySets(reorder, multiple.At(b.TermAs[Nat]("m * l ^ j"), u)))
				smaller, larger, size :=
					b.TermAs[Set[A]]("«primaryFixed»(m * l ^ j)"),
					b.TermAs[Set[A]]("«primaryFixed»(u * m * l ^ j)"),
					b.TermAs[Nat]("l ^ (c + d * j)")
				b.Show(
					"an inclusion of finite sets of equal size is equality",
					By(
						qualifies,
						included,
						counts.At(j, u),
						orders.At(j),
						cardinality.HasSizeDef.At(smaller, size),
						cardinality.HasSizeDef.At(larger, size),
						cardinality.CardSubsetEq.At(smaller, larger)))
			}))
		exhausted := a.Have(
			"the points of ℓ-power order are exhausted by the levels m·ℓ^j",
			"∀x:A. x ∈ group_primary_part(G, l) ⇒ ∃j:num. function_iterate(φ, m * l ^ j, x) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inH := b.Assume()
				r, level := b.ObtainAs[Nat](
					"some positive iterate of φ fixes x, a fixed point of ℓ-power order at the level r",
					"∃r:num. 0 < r ∧ x ∈ «primaryFixed»(r)",
					By(Normalized, inH, recurrent.At(x)))
				j, jDef := b.LetAs[Nat]("j", "nat_multiplicity(l, r)")
				nonzero := b.Have(
					"the level r is nonzero",
					"r ≠ 0",
					ByArith(level))
				u, cofactor := b.ObtainAs[Nat](
					"r is a power of ℓ times a cofactor u prime to ℓ",
					"∃u:num. r = l ^ j * u ∧ ¬(l ∣ u)",
					By(Normalized, two, nonzero, jDef, nat_multiplicity.MultiplicityCofactor.At(l, r)))
				pos := b.Have(
					"the cofactor is positive",
					"0 < u",
					ByArith(level, cofactor, nat_arith.MulZero.At(b.TermAs[Nat]("l ^ j"))))
				degree := b.Have(
					"the level r·m is u·m·ℓ^j",
					"r * m = u * m * l ^ j",
					ByArith(cofactor))
				b.Take(j)
				b.Show(
					"x is fixed at r·m = u·m·ℓ^j, hence at m·ℓ^j, the cofactor u being prime to ℓ",
					BySets(level, cofactor, pos, degree, multiple.At(r, m, x), stable.At(j, u)))
			}))
		a.Show(
			"the tower of levels m·ℓ^j",
			By(orders, exhausted))
	}),
})}
