// tate_rank.go — the rank of the Tate module of the geometric curve's classes of degree zero at a prime ℓ
// other than the characteristic (GeometricPicZeroTateRank).

package curve_tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/numerator_companion"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricPicZeroTateRank — for a prime ℓ other than the characteristic, the classes of degree zero of the
// geometric curve have finite ℓ-torsion and a Tate module free of rank twice the genus. It is the
// fixed-point determinant theorem (tate_module.FixedPointDeterminantTateRank) at the classes of degree zero, the
// Frobenius on them and the companion matrix of the numerator of the zeta function: the classes the r-th
// iterate of the Frobenius fixes are those of the level r (geometric_curve.PicZeroFrobeniusFixed), det(I − Cʳ)
// in number (numerator_companion.ExtensionClassNumberDeterminant), every class comes from a level
// (geometric_curve.GeometricPicZeroUnion), and det C, the genus-th power of the number of constants
// (numerator_companion.NumeratorCompanionTraces), is prime to ℓ.
var GeometricPicZeroTateRank = geometricPicZeroTateRankThm{family.Add(registry.ProofEntry{
	Name: "GeometricPicZeroTateRank",
	Key:  "prop_3e7879f1f7cad4",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "finite(group_torsion(«geometricPicZero», l)) ∧ " +
			"(∃e:(num → num → set(prod(set(A), set(A)))). " +
			"    indexed_module_basis(adic_integer_ring(l), " +
			"        tate_module(«geometricPicZero», l), " +
			"        2 * «genus», " +
			"        e))",
		Abbrev: Abbrev{
			// The companion matrix of the numerator of the zeta function, and the classes of degree
			// zero the r-th iterate of the Frobenius fixes.
			{Name: "companion", Text: "curve_numerator_matrix( " +
				"    restrict_ring(field_ring(X.ambient), X.functions), " +
				"    X.constants, " +
				"    X.chart0, " +
				"    X.chart1, " +
				"    X.overlap)"},
			{Name: "fixedClasses", Text: "λr:num. " +
				"    {C:set(prod(set(A), set(A))) | " +
				"        C ∈ «geometricPicZero».carrier ∧ function_iterate(«frobeniusOnClasses», r, C) = C}"},
		},
	}, func(a *Argument, x Fact, l *Expr[Nat], prime, coprime Fact) {
		q, g := a.TermAs[Nat]("card(X.constants)"), a.TermAs[Nat]("«genus»")
		determinant := a.Have(
			"ℓ does not divide the determinant of the companion "+
				"matrix, the genus-th power of the number of constants",
			"¬(l ∣ determinant(int_ring, 2 * «genus», «companion»))",
			By(
				prime,
				coprime,
				numerator_companion.NumeratorCompanionTraces.Read(x),
				int_pow.OfNumPow.At(q, g),
				int_divides.OfNumDivides.At(l, a.TermAs[Nat]("card(X.constants) ^ «genus»")),
				nat_prime.PrimeDividesPower.At(l, q, g)))
		fixed := a.Have(
			"the classes the r-th iterate of the Frobenius fixes are those of the level r",
			"∀r:num. 0 < r ⇒ «fixedClasses»(r) = «levelImage»(r)",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				positive := b.Assume()
				b.Show(
					"the r-th power of the Frobenius is its r-th iterate",
					By(b.Simplified(
						GroupPremises(positive, geometric_curve.PicZeroFrobeniusFixed.Read(x).At(r)),
						Fwd(geometric_curve.FrobeniusPowersOnClasses))))
			}))
		counted := a.Have(
			"they are finitely many, det(I − Cʳ) in number",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"0 < r"},
				Conclusion: "finite(«fixedClasses»(r)) ∧ " +
					"&card(«fixedClasses»(r)) = " +
					"determinant(int_ring, " +
					"    2 * «genus», " +
					"    matrix_sub(int_ring, " +
					"        matrix_identity(int_ring, 2 * «genus»), " +
					"        matrix_pow(int_ring, 2 * «genus», «companion», r)))",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				positive := b.Assume()
				level := b.Conjuncts(
					GroupPremises(positive, geometric_curve.LevelPicZeroFinite.Read(x).At(r)),
					"the classes of degree zero of the level r form an abelian group",
					"which is finite")
				carrier := b.Term("«levelPicZero»(r).carrier")
				image := b.Have(
					"their image is finite and as large as they are, the extension of constants being one-to-one",
					"finite(«levelImage»(r)) ∧ card(«levelImage»(r)) = card(«levelPicZero»(r).carrier)",
					By(
						positive,
						level[1],
						geometric_curve.PicZeroExtensionInjective.Read(x).At(r),
						At(cardinality.CardImageInj, b.Term("«toGeometricClass»"), carrier),
						At(finite_set.FiniteImage, b.Term("«toGeometricClass»"), carrier)))
				b.Show(
					"and the class number of the level r is det(I − Cʳ)",
					By(positive, fixed.At(r), image, numerator_companion.ExtensionClassNumberDeterminant.Read(x).At(r)))
			}))
		exhausted := a.Have(
			"every class of degree zero of ℓ-power order is fixed by "+
				"an iterate of the Frobenius, coming from a finite level",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ group_primary_part(«geometricPicZero», l)"},
				Conclusion: "∃r:num. 0 < r ∧ function_iterate(«frobeniusOnClasses», r, C) = C",
			},
			Derive(func(b *Argument) {
				b.FixAs[picardClass]("C")
				in := b.Assume()
				r, level := b.ObtainAs[Nat](
					"C, a class of degree zero, comes from a level r",
					"∃r:num. 0 < r ∧ C ∈ «levelImage»(r)",
					BySets(
						in,
						abelian_torsion.GroupPrimaryPartDef.At(
							b.TermAs[group.GroupOps[picardClass]]("«geometricPicZero»"), l),
						geometric_curve.GeometricPicZeroUnion.Read(x)),
					Named("r"))
				b.Take(r)
				b.Show(
					"so the r-th iterate fixes it",
					BySets(level, fixed.At(r)))
			}))
		a.Show(
			"the companion determinant gives the Tate rank",
			By(
				prime,
				determinant,
				exhausted,
				counted,
				geometric_curve.GeometricPicZeroGroup.Read(x),
				numerator_companion.NumeratorCompanionTraces.Read(x),
				group_homomorphism.GroupIsomorphismDef,
				At(
					tate_module.FixedPointDeterminantTateRank,
					a.Term("«geometricPicZero»"),
					a.Term("«frobeniusOnClasses»"),
					a.Term("«companion»"),
					a.Term("2 * «genus»"),
					l)))
	}),
	Reading: "No Jacobian is used: the class numbers of the levels are " +
		"determinants of an integer matrix built from the numerator of the zeta " +
		"function. ℓ prime to the number of constants is what makes that matrix " +
		"invertible modulo ℓ. At genus zero the group is trivial and the basis is empty.",
})}
