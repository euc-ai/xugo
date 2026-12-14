// fixed_point_rank.go — the Tate rank of an abelian group whose fixed points
// are counted by a determinant (FixedPointDeterminantTateRank).

package tate_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/sylow"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/characteristic_polynomial"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// FixedPointDeterminantTateRank — let φ be an endomorphism of an abelian
// group, ℓ a prime and C a d × d integer matrix whose determinant ℓ does not
// divide. If each point of ℓ-power order is fixed by some positive iterate of
// φ, and the r-th iterate fixes finitely many points, det(I − Cʳ) in number,
// then the ℓ-torsion is finite and the ℓ-adic Tate module is free of rank d.
// Each iterate fixes the unit, so the counts are positive, and their
// valuations at ℓ grow by d along the levels u·m·ℓ^j, u prime to ℓ
// (characteristic_polynomial.IntegerDeterminantMultiplicityGrowth); the fixed
// points of ℓ-power order along the levels m·ℓ^j then number ℓ^(c + d·j) and
// exhaust the ℓ-primary part (sylow.PrimaryFixedPointTower), and such growth is the
// rank (PrimaryGrowthSlopeIsRank).
var FixedPointDeterminantTateRank = fixedPointDeterminantTateRankThm{family.Add(registry.ProofEntry{
	Name: "FixedPointDeterminantTateRank",
	Key:  "prop_6500cf3a67ed6bff",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀φ:(A → A). ∀C:(num → num → int). ∀d l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"group_homomorphism(G, G, φ)",
			"matrix_over(int_ring, d, C)",
			"¬(l ∣ determinant(int_ring, d, C))",
			"∀x:A. x ∈ group_primary_part(G, l) ⇒ (∃r:num. 0 < r ∧ function_iterate(φ, r, x) = x)",
			"∀r:num. 0 < r ⇒ finite(«fixedAt»(r))",
			"∀r:num. " +
				"    0 < r ⇒ " +
				"    int_of_num(card(«fixedAt»(r))) = " +
				"    determinant(int_ring, " +
				"        d, " +
				"        matrix_sub(int_ring, matrix_identity(int_ring, d), matrix_pow(int_ring, d, C, r)))",
		},
		Conclusion: "finite(group_torsion(G, l)) ∧ " +
			"(∃e:(num → num → A). indexed_module_basis(adic_integer_ring(l), tate_module(G, l), d, e))",
		Abbrev: Abbrev{
			// The points of G the r-th iterate of φ fixes.
			{Name: "fixedAt", Text: "λr:num. {x:A | x ∈ G.carrier ∧ function_iterate(φ, r, x) = x}"},
		},
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		φ *Arrow[A, A],
		C *Arrow2[Nat, Nat, Int],
		d, l *Expr[Nat],
		prime Fact,
		abelian abelian_group.AbelianGroupFact[on.G],
		hom, over, unit, recurrent, finite, counts Fact,
	) {
		grp := abelian_group.GroupOn.Read(abelian)
		positive := a.Have(
			"each positive iterate of φ fixes at least one point",
			"∀r:num. 0 < r ⇒ 0 < card(«fixedAt»(r))",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				level := b.Assume()
				fixesOne := b.Have(
					"the r-th iterate of φ, an endomorphism, fixes the unit",
					"G.one ∈ «fixedAt»(r)",
					By(
						hom,
						group.OneIn.Read(grp),
						group_homomorphism.IterateHom.At(G, φ, r),
						group_homomorphism.MapOne.At(G, G, b.TermAs[Fun[A, A]]("function_iterate(φ, r)"))))
				b.Show(
					"a finite set holding a point counts one more than the rest of it",
					ByArith(
						level,
						finite.At(r),
						fixesOne,
						cardinality.CountsOneMore.At(b.TermAs[Set[A]]("«fixedAt»(r)"), b.TermAs[A]("G.one"))))
			}))
		m, c, growth := a.Obtain2As[Nat, Nat](
			"the valuation at ℓ of the number of fixed points "+
				"grows by d along the levels u·m·ℓ^j, u prime to ℓ",
			"∃m c:num. "+
				"    0 < m ∧ "+
				"    (∀j u:num. "+
				"        0 < u ∧ ¬(l ∣ u) ⇒ nat_multiplicity(l, card(«fixedAt»(u * m * l ^ j))) = c + d * j)",
			By(
				over,
				prime,
				unit,
				positive,
				counts,
				characteristic_polynomial.IntegerDeterminantMultiplicityGrowth.At(
					C,
					a.TermAs[Fun[Nat, Nat]]("λr:num. card(«fixedAt»(r))"),
					d,
					l)))
		tower := a.Conjuncts(
			GroupPremises(
				prime, abelian, hom, recurrent, finite, growth, sylow.PrimaryFixedPointTower.At(G, φ, d, l, m, c)),
			"the fixed points of ℓ-power order along the levels m·ℓ^j number ℓ^(c + d·j)",
			"and exhaust the ℓ-primary part")
		a.Show(
			"the growth of the fixed points of ℓ-power order along the iterates of φ is the rank",
			By(prime, abelian, hom, tower[0], tower[1], PrimaryGrowthSlopeIsRank.At(G, φ, l, m, c, d)))
	}),
})}
