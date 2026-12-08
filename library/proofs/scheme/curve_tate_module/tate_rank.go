// tate_rank.go — the rank of the Tate module of the geometric curve's classes of degree zero at a prime ℓ
// other than the characteristic (GeometricPicZeroTateRank), the levels m·ℓ^j along which the fixed classes
// of ℓ-power order grow (PrimaryFixedClassTower), and their number at one level (PrimaryFixedClassCount).

package curve_tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/sylow"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/numerator_companion"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricPicZeroTateRank — for a prime ℓ other than the characteristic, the classes of degree zero of the
// geometric curve have finite ℓ-torsion and a Tate module free of rank twice the genus: the classes of ℓ-power
// order fixed by the iterates of the Frobenius along the levels m·ℓ^j grow like ℓ^(c + 2g·j) and exhaust the
// ℓ-primary part, and such growth is the rank.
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
	}, func(
		a *Argument,
		x Fact,
		l *Expr[Nat],
		prime, coprime Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		closed, sub, curve := curveX.Closed, curveX.Subfield, curveX.Smooth
		pic := a.TermAs[group.GroupOps[picardClass]]("«geometricPicZero»")
		frobenius := a.TermAs[Fun[picardClass, picardClass]]("«frobeniusOnClasses»")
		m, c, tower := a.Obtain2As[Nat, Nat](
			"along the levels m·ℓ^j the fixed classes of ℓ-power "+
				"order number ℓ^(c + 2g·j) and exhaust the ℓ-primary part",
			"∃m c:num. "+
				"    0 < m ∧ "+
				"    (∀j:num. has_size(«primaryFixed»(m * l ^ j), l ^ (c + 2 * «genus» * j))) ∧ "+
				"    (∀C:set(prod(set(A), set(A))). "+
				"        C ∈ group_primary_part(«geometricPicZero», l) ⇒ (∃j:num. C ∈ «primaryFixed»(m * l ^ j)))",
			By(closed, sub, curve, prime, coprime, PrimaryFixedClassTower.Read(x).At(l)))
		parts := a.Conjuncts(
			tower,
			"m is positive",
			"the fixed classes of ℓ-power order along m·ℓ^j number ℓ^(c + 2g·j)",
			"and exhaust the ℓ-primary part")
		geometric := a.Have(
			"the classes of degree zero form an abelian group, of which the Frobenius is an endomorphism",
			"abelian_group_on(«geometricPicZero») ∧ "+
				"group_homomorphism(«geometricPicZero», «geometricPicZero», «frobeniusOnClasses»)",
			By(
				closed,
				sub,
				curve,
				geometric_curve.GeometricPicZeroGroup.Read(x),
				group_homomorphism.IsomorphismHomomorphism.At(pic, pic, frobenius)))
		action := a.Have(
			"the r-th power of the Frobenius acts on classes as the r-th iterate of its action",
			"∀n:num. ∀C:set(prod(set(A), set(A))). "+
				"    «frobeniusPowerOnClasses»(n, C) = function_iterate(«frobeniusOnClasses», n, C)",
			By(geometric_curve.FrobeniusPowersOnClasses.At(a.TermAs[smooth_curve.CurveModel[A]]("X"))))
		orders := a.Simplified(parts[1], Fwd(action))
		fixedAlong := a.Simplified(parts[2], Fwd(action))
		exhaust := a.Have(
			"every class of ℓ-power order is fixed by one of the iterates of the Frobenius along m·ℓ^j",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ group_primary_part(«geometricPicZero», l)"},
				Conclusion: "∃j:num. function_iterate(«frobeniusOnClasses», m * l ^ j, C) = C",
			},
			By(fixedAlong))
		a.Show(
			"the growth of the fixed classes of ℓ-power order along the iterates of the Frobenius is the rank",
			By(
				prime,
				geometric,
				orders,
				exhaust,
				tate_module.PrimaryGrowthSlopeIsRank.At(pic, frobenius, l, m, c, a.TermAs[Nat]("2 * «genus»"))))
	}),
	Reading: "No Jacobian is used: the class numbers of the levels are " +
		"determinants of an integer matrix built from the numerator of the zeta " +
		"function. ℓ prime to the number of constants is what makes that matrix " +
		"invertible modulo ℓ. At genus zero the group is trivial and the basis is empty.",
})}

// PrimaryFixedClassTower — for a prime ℓ other than the characteristic there are m > 0 and c such that, for
// every j, the classes of ℓ-power order the (m·ℓ^j)-th power of the Frobenius fixes number ℓ^(c + 2g·j), and
// every class of ℓ-power order is fixed by one of these powers. Along the levels b·m·ℓ^j with b prime to ℓ the
// ℓ-part of the class number is ℓ^(c + 2g·j), so the fixed classes of ℓ-power order at b·m·ℓ^j, which hold
// those at m·ℓ^j, are no more; and a class of ℓ-power order comes from some level r, so it is fixed at
// r·m = b·m·ℓ^j with b the part of r prime to ℓ, hence at m·ℓ^j.
var PrimaryFixedClassTower = primaryFixedClassTowerThm{family.Add(registry.ProofEntry{
	Name: "PrimaryFixedClassTower",
	Key:  "prop_102eba807373f60b",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "∃m c:num. " +
			"    0 < m ∧ " +
			"    (∀j:num. has_size(«primaryFixed»(m * l ^ j), l ^ (c + 2 * «genus» * j))) ∧ " +
			"    (∀C:set(prod(set(A), set(A))). " +
			"        C ∈ group_primary_part(«geometricPicZero», l) ⇒ (∃j:num. C ∈ «primaryFixed»(m * l ^ j)))",
	}, func(
		a *Argument,
		x Fact,
		l *Expr[Nat],
		prime, coprime Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		closed, sub, curve := curveX.Closed, curveX.Subfield, curveX.Smooth
		pic := a.TermAs[group.GroupOps[picardClass]]("«geometricPicZero»")
		_, sDef := a.LetAs[Fun[Nat, Set[picardClass]]]("S", "«primaryFixed»")
		m, c, growth := a.Obtain2As[Nat, Nat](
			"the valuation at ℓ of the class number grows by 2g along the levels u·m·ℓ^j, u prime to ℓ",
			"∃m c:num. "+
				"    0 < m ∧ (∀j u:num. 0 < u ∧ ¬(l ∣ u) ⇒ «levelValuation»(u * m * l ^ j) = c + 2 * «genus» * j)",
			By(closed, sub, curve, prime, coprime, numerator_companion.ClassNumberGrowth.Read(x).At(l)))
		tower := a.Conjuncts(
			growth,
			"m is positive",
			"at the level u·m·ℓ^j, u prime to ℓ, the valuation is c + 2g·j")
		sizes := a.Have(
			"the classes of ℓ-power order the r-th power of the Frobenius "+
				"fixes number ℓ to the valuation of the class number of the level r",
			"∀r:num. 0 < r ⇒ has_size(S(r), l ^ «levelValuation»(r))",
			Simp(Fwd(sDef)),
			By(closed, sub, curve, prime, PrimaryFixedClassCount.Read(x).AsFact().At(l)))
		period := a.Have(
			"a class the d-th power of the Frobenius fixes, every multiple of d fixes",
			Statement{
				Binders:    "∀d n:num. ∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"«frobeniusPowerOnClasses»(d, C) = C"},
				Conclusion: "«frobeniusPowerOnClasses»(d * n, C) = C",
			},
			By(geometric_curve.FrobeniusPowersOnClasses.At(a.TermAs[smooth_curve.CurveModel[A]]("X"))))
		stage := a.Have(
			"the fixed classes of ℓ-power order at each level",
			"∀r:num. ∀C:set(prod(set(A), set(A))). "+
				"    C ∈ S(r) ⇔ "+
				"    C ∈ group_primary_part(«geometricPicZero», l) ∧ «frobeniusPowerOnClasses»(r, C) = C",
			Simp(Fwd(sDef)),
			BySets())
		primaryClasses := a.Have(
			"the classes of ℓ-power order are classes of degree zero",
			"group_primary_part(«geometricPicZero», l) ⊆ «geometricPicZero».carrier",
			BySets(abelian_torsion.GroupPrimaryPartDef.At(pic, l)))
		fixed := a.Have(
			"the classes a positive level brings are those its power of the Frobenius fixes",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"0 < r"},
				Conclusion: "«levelImage»(r) = " +
					"{C:set(prod(set(A), set(A))) | " +
					"    C ∈ «geometricPicZero».carrier ∧ «frobeniusPowerOnClasses»(r, C) = C}",
			},
			By(geometric_curve.PicZeroFrobeniusFixed.Read(x)))
		union := a.Have(
			"every geometric class comes from some positive level",
			"«geometricPicZero».carrier = ⋃{«levelImage»(r) | r:num | 0 < r}",
			By(geometric_curve.GeometricPicZeroUnion.Read(x)))
		two := a.Have(
			"a prime is at least two",
			"2 ≤ l",
			By(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		positivePower := a.Have(
			"every power of the prime is positive",
			"∀j:num. 0 < l ^ j",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"the prime is nonzero",
					ByArith(two, nat_order.PowPositive.At(l, j)))
			}))
		counts := a.Have(
			"the fixed classes of ℓ-power order are as many at every level u·m·ℓ^j, u prime to ℓ",
			"∀j u:num. 0 < u ∧ ¬(l ∣ u) ⇒ has_size(S(u * m * l ^ j), l ^ (c + 2 * «genus» * j))",
			Derive(func(b *Argument) {
				j, u := b.FixAs[Nat]("j"), b.FixAs[Nat]("u")
				qualifies := b.Assume()
				pos := b.Have(
					"this level is positive",
					"0 < u * m * l ^ j",
					By(
						qualifies,
						growth,
						nat_order.MulPositive.At(u, m),
						nat_order.MulPositive.At(b.TermAs[Nat]("u * m"), b.TermAs[Nat]("l ^ j")),
						positivePower.At(j)))
				b.Show(
					"there they number ℓ to the valuation c + 2g·j",
					By(qualifies, pos, sizes.At(b.TermAs[Nat]("u * m * l ^ j")), tower[1].At(j, u)))
			}))
		primeToOne := a.Have(
			"one is prime to ℓ",
			"¬(l ∣ 1)",
			ByArith(two, nat_divides.DividesOne.At(l)))
		orders := a.Have(
			"the orders along the tower grow with slope twice the genus",
			"∀j:num. has_size(S(m * l ^ j), l ^ (c + 2 * «genus» * j))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"at u = 1, which is prime to ℓ",
					ByArith(primeToOne, counts.At(j, b.TermAs[Nat]("1")), nat_arith.OneMul.At(m)))
			}))
		multiple := a.Have(
			"fixed classes of ℓ-power order remain fixed at multiples of the level",
			"∀d n:num. ∀C:set(prod(set(A), set(A))). C ∈ S(d) ⇒ C ∈ S(d * n)",
			Derive(func(b *Argument) {
				d, n := b.FixAs[Nat]("d"), b.FixAs[Nat]("n")
				C := b.FixAs[picardClass]("C")
				f := b.Assume()
				b.Show(
					"the (d·n)-th power of the Frobenius fixes what its d-th power fixes",
					By(f, stage.At(d, C), stage.At(b.TermAs[Nat]("d * n"), C), period.At(d, n, C)))
			}))
		nest := a.Have(
			"the stages are nested along divisibility",
			"∀d n:num. S(d) ⊆ S(d * n)",
			Derive(func(b *Argument) {
				d, n := b.FixAs[Nat]("d"), b.FixAs[Nat]("n")
				b.Show(
					"S(d) lies in S(d·n) member by member",
					By(
						multiple.At(d, n),
						set_basic.SubsetDef.At(
							b.TermAs[Set[picardClass]]("S(d)"),
							b.TermAs[Set[picardClass]]("S(d * n)"))))
			}))
		stable := a.Have(
			"a multiplier prime to ℓ adds no fixed class of ℓ-power order",
			"∀j u:num. 0 < u ∧ ¬(l ∣ u) ⇒ S(u * m * l ^ j) = S(m * l ^ j)",
			Derive(func(b *Argument) {
				j, u := b.FixAs[Nat]("j"), b.FixAs[Nat]("u")
				qualifies := b.Assume()
				reorder := b.Have(
					"the level m·ℓ^j taken u times is u·m·ℓ^j",
					"m * l ^ j * u = u * m * l ^ j",
					ByArith())
				included := b.Have(
					"the smaller level's fixed classes lie in the larger one's",
					"S(m * l ^ j) ⊆ S(u * m * l ^ j)",
					By(Normalized, reorder, nest.At(b.TermAs[Nat]("m * l ^ j"), u)))
				smaller, larger, size :=
					b.TermAs[Set[picardClass]]("S(m * l ^ j)"),
					b.TermAs[Set[picardClass]]("S(u * m * l ^ j)"),
					b.TermAs[Nat]("l ^ (c + 2 * «genus» * j)")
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
		someLevel := a.Have(
			"every class of ℓ-power order is fixed at a positive level",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ group_primary_part(«geometricPicZero», l)"},
				Conclusion: "∃r:num. 0 < r ∧ C ∈ S(r)",
			},
			Derive(func(b *Argument) {
				C := b.FixAs[picardClass]("C")
				inH := b.Assume()
				covered := b.Have(
					"the class is in the union of the images of the levels",
					"C ∈ ⋃{«levelImage»(r) | r:num | 0 < r}",
					BySets(inH, primaryClasses, union))
				r, image := b.ObtainAs[Nat](
					"some positive level r brings C",
					"∃r:num. 0 < r ∧ C ∈ «levelImage»(r)",
					By(
						covered,
						set_basic.InIndexedUnions.At(
							b.TermAs[Fun2[Nat, picardClass, Bool]]("λr:num. «levelImage»(r)"),
							b.TermAs[Set[Nat]]("λr:num. 0 < r"),
							C)))
				b.Take(r)
				b.Show(
					"the classes the level r brings are those its power of the Frobenius fixes",
					BySets(inH, image, fixed.At(r), stage.At(r, C)))
			}))
		exhausted := a.Have(
			"the classes of ℓ-power order are exhausted by the levels m·ℓ^j",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ group_primary_part(«geometricPicZero», l)"},
				Conclusion: "∃j:num. C ∈ S(m * l ^ j)",
			},
			Derive(func(b *Argument) {
				C := b.FixAs[picardClass]("C")
				inH := b.Assume()
				r, level := b.ObtainAs[Nat](
					"some positive level r fixes C",
					"∃r:num. 0 < r ∧ C ∈ S(r)",
					By(inH, someLevel.At(C)))
				j := b.TermAs[Nat]("nat_multiplicity(l, r)")
				nonzero := b.Have(
					"the level r is nonzero",
					"r ≠ 0",
					ByArith(level))
				u, cofactor := b.ObtainAs[Nat](
					"r is a power of ℓ times a cofactor u prime to ℓ",
					"∃u:num. r = l ^ nat_multiplicity(l, r) * u ∧ ¬(l ∣ u)",
					By(two, nonzero, nat_multiplicity.MultiplicityCofactor.At(l, r)))
				pos := b.Have(
					"the cofactor is positive",
					"0 < u",
					ByArith(level, cofactor, nat_arith.MulZero.At(b.TermAs[Nat]("l ^ nat_multiplicity(l, r)"))))
				degree := b.Have(
					"the level r·m is u·m·ℓ^j",
					"r * m = u * m * l ^ nat_multiplicity(l, r)",
					By(
						cofactor,
						nat_arith.MulAssoc.At(b.TermAs[Nat]("l ^ nat_multiplicity(l, r)"), u, m),
						nat_arith.MulSym.At(b.TermAs[Nat]("l ^ nat_multiplicity(l, r)"), b.TermAs[Nat]("u * m"))))
				b.Take(j)
				b.Show(
					"C is fixed at r·m = u·m·ℓ^j, hence at m·ℓ^j, the cofactor u being prime to ℓ",
					By(level, cofactor, pos, degree, multiple.At(r, m, C), stable.At(j, u)))
			}))
		a.Take(m)
		a.Take(c)
		a.Show(
			"the tower of levels m·ℓ^j",
			By(growth, a.Simplified(orders, Fwd(sDef)), a.Simplified(exhausted, Fwd(sDef))))
	}),
})}

// PrimaryFixedClassCount — for a prime ℓ and a level r > 0, the classes of ℓ-power order of the geometric curve
// that the r-th power of the Frobenius fixes number ℓ to the valuation at ℓ of the class number of the level r:
// they are the image of the ℓ-primary part of the classes of degree zero of the level, which extension of the
// constants embeds, and in that finite abelian group the ℓ-primary part is the Sylow ℓ-subgroup.
var PrimaryFixedClassCount = primaryFixedClassCountThm{family.Add(registry.ProofEntry{
	Name: "PrimaryFixedClassCount",
	Key:  "prop_9f1b8e0d83dbb4d8",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l r:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"0 < r",
		},
		Conclusion: "has_size(«primaryFixed»(r), l ^ «levelValuation»(r))",
	}, func(
		a *Argument,
		x Fact,
		l, r *Expr[Nat],
		prime, pos Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		closed, sub, curve := curveX.Closed, curveX.Subfield, curveX.Smooth
		pic := a.TermAs[group.GroupOps[picardClass]]("«geometricPicZero»")
		level := a.TermAs[group.GroupOps[picardClass]]("«levelPicZero»(r)")
		E := a.TermAs[Set[picardClass]]("«levelPicZero»(r).carrier")
		D := a.TermAs[Set[picardClass]]("group_primary_part(«levelPicZero»(r), l)")
		H := a.TermAs[Set[picardClass]]("group_primary_part(«geometricPicZero», l)")
		f := a.TermAs[Fun[picardClass, picardClass]]("«toGeometricClass»")
		embedding := a.Have(
			"extension of the constants embeds the classes of degree zero of the level",
			"group_homomorphism(«levelPicZero»(r), «geometricPicZero», «toGeometricClass») ∧ "+
				"injective_on(«levelPicZero»(r).carrier, «toGeometricClass»)",
			By(closed, sub, curve, pos, geometric_curve.PicZeroExtensionInjective.Read(x).At(r)))
		levelGroup := a.Have(
			"the level has a finite abelian group of classes of degree zero",
			"abelian_group_on(«levelPicZero»(r)) ∧ finite(«levelPicZero»(r).carrier)",
			By(closed, sub, curve, pos, geometric_curve.LevelPicZeroFinite.Read(x).At(r)))
		fixed := a.Have(
			"the classes the level brings are those its power of the Frobenius fixes",
			"«levelImage»(r) = "+
				"{C:set(prod(set(A), set(A))) | "+
				"    C ∈ «geometricPicZero».carrier ∧ «frobeniusPowerOnClasses»(r, C) = C}",
			By(closed, sub, curve, pos, geometric_curve.PicZeroFrobeniusFixed.Read(x).At(r)))
		inLevel := a.Have(
			"the ℓ-primary part of the level lies in the level",
			"group_primary_part(«levelPicZero»(r), l) ⊆ «levelPicZero»(r).carrier",
			BySets(abelian_torsion.GroupPrimaryPartDef.At(level, l)))
		reflects := a.Have(
			"extension puts a class of the level in the ℓ-primary "+
				"part exactly when the class has ℓ-power order",
			Statement{
				Binders:    "∀Y:set(prod(set(A), set(A))).",
				Hypotheses: []string{"Y ∈ «levelPicZero»(r).carrier"},
				Conclusion: "«toGeometricClass»(Y) ∈ group_primary_part(«geometricPicZero», l) ⇔ " +
					"Y ∈ group_primary_part(«levelPicZero»(r), l)",
			},
			By(embedding, abelian_torsion.InjectiveHomomorphismPrimaryPart.AsFact().At(level, pic, f, l)))
		filtered := a.Have(
			"so the image of the ℓ-primary part of the level is the image of the level cut to ℓ-power order",
			"image(«toGeometricClass», group_primary_part(«levelPicZero»(r), l)) = "+
				"group_primary_part(«geometricPicZero», l) ∩ «levelImage»(r)",
			By(inLevel, reflects, set_image.ImageOfReflectedSubset.At(f, E, D, H)))
		primaryClasses := a.Have(
			"the classes of ℓ-power order are classes of degree zero",
			"group_primary_part(«geometricPicZero», l) ⊆ «geometricPicZero».carrier",
			BySets(abelian_torsion.GroupPrimaryPartDef.At(pic, l)))
		intersection := a.Have(
			"the fixed classes of ℓ-power order are the classes of ℓ-power order among the fixed classes",
			"«primaryFixed»(r) = "+
				"group_primary_part(«geometricPicZero», l) ∩ "+
				"{C:set(prod(set(A), set(A))) | "+
				"    C ∈ «geometricPicZero».carrier ∧ «frobeniusPowerOnClasses»(r, C) = C}",
			By(
				primaryClasses,
				set_basic.SeparationOfSubset.At(
					H,
					a.TermAs[Set[picardClass]]("«geometricPicZero».carrier"),
					a.TermAs[Set[picardClass]](
						"λC:set(prod(set(A), set(A))). «frobeniusPowerOnClasses»(r, C) = C"))))
		image := a.Have(
			"the fixed classes of ℓ-power order are the image of the ℓ-primary part of the level",
			"«primaryFixed»(r) = image(«toGeometricClass», group_primary_part(«levelPicZero»(r), l))",
			By(intersection, filtered, fixed))
		grp := a.Have(
			"the level group is a group",
			"group_on(«levelPicZero»(r))",
			By(levelGroup, abelian_group.GroupOn))
		subgroup := a.Have(
			"its ℓ-primary part is a subgroup",
			"subgroup(«levelPicZero»(r), group_primary_part(«levelPicZero»(r), l))",
			By(levelGroup, abelian_torsion.GroupPrimaryPartSubgroup.At(level, l)))
		order := a.Have(
			"the ℓ-primary part is the Sylow subgroup, of order the ℓ-part of the class number",
			"card(group_primary_part(«levelPicZero»(r), l)) = "+
				"l ^ nat_multiplicity(l, card(«levelPicZero»(r).carrier))",
			By(
				prime,
				levelGroup,
				subgroup,
				nat_prime.PrimeAtLeastTwo.At(l),
				sylow.AbelianPrimaryPartSylow.At(level, l),
				sylow.SylowOrder.Read(grp).At(l, D)))
		finitePart := a.Have(
			"a subgroup of the finite level group is finite",
			"finite(group_primary_part(«levelPicZero»(r), l))",
			By(levelGroup, group.SubgroupSubset.Read(subgroup), finite_set.FiniteSubset.At(D, E)))
		primarySize := a.Have(
			"so the classes of ℓ-power order of the level are as many as the ℓ-part of its class number",
			"has_size(group_primary_part(«levelPicZero»(r), l), l ^ «levelValuation»(r))",
			By(order, finitePart, cardinality.HasSizeDef, curve_degree.CurvePicZeroGroupDef))
		injective := a.Have(
			"extension stays injective on the ℓ-primary part of the level",
			"injective_on(group_primary_part(«levelPicZero»(r), l), «toGeometricClass»)",
			By(inLevel, embedding, functions.InjectiveOnSubset.At(f, D, E)))
		a.Show(
			"an injective map keeps the number of elements",
			By(
				injective,
				image,
				primarySize,
				cardinality.HasSizeImageInj.At(f, D, a.TermAs[Nat]("l ^ «levelValuation»(r)"))))
	}),
})}
