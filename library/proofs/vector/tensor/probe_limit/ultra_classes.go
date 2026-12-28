// ultra_classes.go — classes of real sequences along an ultrafilter: a class
// equality and a class bound carried across a large set on which two
// sequences agree, a class bound carried along a class equality, class
// bounds and class equalities composed, the class of a difference of two
// sequences, constants compared through the classes they bound, and the one
// constant class a sequence can have.

package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

// UltraEqualTransfer — a sequence that agrees on a large set with a sequence
// of a known class has that class: for a tolerance ε the set where the two
// agree and the second lies within ε of the class is large, and there the
// first lies within ε of it.
var UltraEqualTransfer = ultraEqualTransferThm{family.Add(registry.ProofEntry{
	Name: "UltraEqualTransfer",
	Key:  "prop_97b5122c23d1f235",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀a b c:(D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | a(i) = b(i)} ∈ U",
			"ultra_equal(U, b, c)",
		},
		Conclusion: "ultra_equal(U, a, c)",
	}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b, c *Arrow[D, Real], ultra, agree, near Fact) {
		arg.Show(
			"a lies within every positive tolerance of c on a large set",
			Unfold(UltraEqualDef),
			Derive(func(d *Argument) {
				d.FixAs[Real]("ε")
				positive := d.Assume()
				meet := d.Have(
					"a agrees with b and b lies within ε of c on one large set",
					"{i:D | a(i) = b(i)} ∩ {i:D | |b(i) - c(i)| < ε} ∈ U",
					By(ultra, agree, near, positive, ultrafilter.UltraOnDef))
				within := d.Have(
					"there a lies within ε of c",
					"∀i:D. a(i) = b(i) ∧ |b(i) - c(i)| < ε ⇒ |a(i) - c(i)| < ε",
					Derive(func(e *Argument) {
						e.FixAs[D]("i")
						both := e.Assume()
						e.Show(
							"a(i) is b(i)",
							ByArith(both))
					}))
				inside := d.Have(
					"the large set lies in the set where a is within ε of c",
					"{i:D | a(i) = b(i)} ∩ {i:D | |b(i) - c(i)| < ε} ⊆ {i:D | |a(i) - c(i)| < ε}",
					BySets(within))
				d.Show(
					"which is large with it",
					By(ultra, meet, inside, ultrafilter.UltraOnDef))
			}))
	}),
})}

// UltraBelowTransfer — a class bound passes to a sequence that agrees on a
// large set with the bounding one: for a tolerance ε the set where the bound
// holds up to ε and the two agree is large, and there the bound holds for the
// second up to ε.
var UltraBelowTransfer = ultraBelowTransferThm{family.Add(registry.ProofEntry{
	Name: "UltraBelowTransfer",
	Key:  "prop_5febe9d1cddc8725",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀a b c:(D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_below(U, a, b)",
			"{i:D | b(i) = c(i)} ∈ U",
		},
		Conclusion: "ultra_below(U, a, c)",
	}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b, c *Arrow[D, Real], ultra, below, agree Fact) {
		arg.Show(
			"a lies below c up to every positive tolerance on a large set",
			Unfold(UltraBelowDef),
			Derive(func(d *Argument) {
				d.FixAs[Real]("ε")
				positive := d.Assume()
				meet := d.Have(
					"a lies below b up to ε and b agrees with c on one large set",
					"{i:D | a(i) < b(i) + ε} ∩ {i:D | b(i) = c(i)} ∈ U",
					By(ultra, below, agree, positive, ultrafilter.UltraOnDef))
				under := d.Have(
					"there a lies below c up to ε",
					"∀i:D. a(i) < b(i) + ε ∧ b(i) = c(i) ⇒ a(i) < c(i) + ε",
					Derive(func(e *Argument) {
						e.FixAs[D]("i")
						both := e.Assume()
						e.Show(
							"b(i) is c(i)",
							ByArith(both))
					}))
				inside := d.Have(
					"the large set lies in the set where a is below c up to ε",
					"{i:D | a(i) < b(i) + ε} ∩ {i:D | b(i) = c(i)} ⊆ {i:D | a(i) < c(i) + ε}",
					BySets(under))
				d.Show(
					"which is large with it",
					By(ultra, meet, inside, ultrafilter.UltraOnDef))
			}))
	}),
})}

// UltraEqualBelow — a class bound passes to a sequence of the class of the
// bounded one: for a tolerance ε, a lies within ε / 2 of b and b below c up
// to ε / 2 on two large sets, their meet is large, and there a lies below c
// up to ε.
var UltraEqualBelow = ultraEqualBelowThm{family.Add(registry.ProofEntry{
	Name: "UltraEqualBelow",
	Key:  "prop_c3dc4a475a49ad3d",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀a b c:(D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_equal(U, a, b)",
			"ultra_below(U, b, c)",
		},
		Conclusion: "ultra_below(U, a, c)",
	}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b, c *Arrow[D, Real], ultra, equal, below Fact) {
		bound := arg.Have(
			"b lies below c up to every positive tolerance on a large set",
			"∀ε:real. &0 < ε ⇒ {i:D | b(i) < c(i) + ε} ∈ U",
			By(below, UltraBelowDef))
		carried := arg.Have(
			"so a lies below c up to every positive tolerance on a large set",
			"∀ε:real. &0 < ε ⇒ {i:D | a(i) < c(i) + ε} ∈ U",
			Derive(func(d *Argument) {
				d.FixAs[Real]("ε")
				positive := d.Assume()
				near := d.Have(
					"a lies within ε / 2 of b on a large set",
					"{i:D | |a(i) - b(i)| < ε / &2} ∈ U",
					ByArith(equal, positive, At(UltraEqualDef.Inst[D](), U, a, b)))
				under := d.Have(
					"and b lies below c up to ε / 2 on a large set",
					"{i:D | b(i) < c(i) + ε / &2} ∈ U",
					ByArith(positive, bound.At(d.TermAs[Real]("ε / &2"))))
				pointwise := d.Have(
					"where both hold, a lies below c up to ε",
					"∀i:D. |a(i) - b(i)| < ε / &2 ∧ b(i) < c(i) + ε / &2 ⇒ a(i) < c(i) + ε",
					ByArith())
				inside := d.Have(
					"so the meet of the two large sets lies in the set where a is below c up to ε",
					"{i:D | |a(i) - b(i)| < ε / &2} ∩ {i:D | b(i) < c(i) + ε / &2} ⊆ {i:D | a(i) < c(i) + ε}",
					BySets(pointwise))
				d.Show(
					"which is large with it",
					By(ultra, near, under, inside, ultrafilter.UltraOnDef))
			}))
		arg.Show(
			"which bounds the class of a by the class of c",
			By(carried, UltraBelowDef))
	}),
})}

// UltraBelowTransitive — a class bound composes: for a tolerance ε, a lies
// below b up to ε / 2 and b below c up to ε / 2 on two large sets, their meet
// is large, and there a lies below c up to ε.
var UltraBelowTransitive = ultraBelowTransitiveThm{family.Add(registry.ProofEntry{
	Name: "UltraBelowTransitive",
	Key:  "prop_51d7df3a76874412",
	Reading: "The order of the classes of real sequences along an ultrafilter is " +
		"transitive: a sequence below a second that is below a third is below the third. A " +
		"bound of classes holds up to every positive tolerance, on a large set that may depend " +
		"on the tolerance, and the values of the two sequences need not be ordered at any index.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀a b c:(D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_below(U, a, b)",
			"ultra_below(U, b, c)",
		},
		Conclusion: "ultra_below(U, a, c)",
	}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b, c *Arrow[D, Real], ultra, first, second Fact) {
		bound := arg.Have(
			"b lies below c up to every positive tolerance on a large set",
			"∀ε:real. &0 < ε ⇒ {i:D | b(i) < c(i) + ε} ∈ U",
			By(second, UltraBelowDef))
		composed := arg.Have(
			"so a lies below c up to every positive tolerance on a large set",
			"∀ε:real. &0 < ε ⇒ {i:D | a(i) < c(i) + ε} ∈ U",
			Derive(func(d *Argument) {
				d.FixAs[Real]("ε")
				positive := d.Assume()
				lower := d.Have(
					"a lies below b up to ε / 2 on a large set",
					"{i:D | a(i) < b(i) + ε / &2} ∈ U",
					ByArith(first, positive, At(UltraBelowDef.Inst[D](), U, a, b)))
				upper := d.Have(
					"and b lies below c up to ε / 2 on a large set",
					"{i:D | b(i) < c(i) + ε / &2} ∈ U",
					ByArith(positive, bound.At(d.TermAs[Real]("ε / &2"))))
				pointwise := d.Have(
					"where both hold, a lies below c up to ε",
					"∀i:D. a(i) < b(i) + ε / &2 ∧ b(i) < c(i) + ε / &2 ⇒ a(i) < c(i) + ε",
					ByArith())
				inside := d.Have(
					"so the meet of the two large sets lies in the set where a is below c up to ε",
					"{i:D | a(i) < b(i) + ε / &2} ∩ {i:D | b(i) < c(i) + ε / &2} ⊆ {i:D | a(i) < c(i) + ε}",
					BySets(pointwise))
				d.Show(
					"which is large with it",
					By(ultra, lower, upper, inside, ultrafilter.UltraOnDef))
			}))
		arg.Show(
			"which bounds the class of a by the class of c",
			By(composed, UltraBelowDef))
	}),
})}

// UltraEqualTransitive — class equality composes: for a tolerance ε, a lies
// within ε / 2 of b and b within ε / 2 of c on two large sets, their meet is
// large, and there a lies within ε of c by the triangle inequality.
var UltraEqualTransitive = ultraEqualTransitiveThm{family.Add(registry.ProofEntry{
	Name: "UltraEqualTransitive",
	Key:  "prop_5253767bb0ff79eb",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀a b c:(D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_equal(U, a, b)",
			"ultra_equal(U, b, c)",
		},
		Conclusion: "ultra_equal(U, a, c)",
	}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b, c *Arrow[D, Real], ultra, first, second Fact) {
		arg.Show(
			"a lies within every positive tolerance of c on a large set",
			Unfold(UltraEqualDef),
			Derive(func(d *Argument) {
				d.FixAs[Real]("ε")
				positive := d.Assume()
				halves := d.Have(
					"a lies within ε / 2 of b and b within ε / 2 of c on large sets",
					"{i:D | |a(i) - b(i)| < ε / &2} ∈ U ∧ {i:D | |b(i) - c(i)| < ε / &2} ∈ U",
					ByArith(positive, first, second, UltraEqualDef))
				meet := d.Have(
					"and both hold on one large set",
					"{i:D | |a(i) - b(i)| < ε / &2} ∩ {i:D | |b(i) - c(i)| < ε / &2} ∈ U",
					By(ultra, halves, ultrafilter.UltraOnDef))
				triangle := d.Have(
					"there a lies within ε of c, by the triangle inequality",
					"∀i:D. |a(i) - b(i)| < ε / &2 ∧ |b(i) - c(i)| < ε / &2 ⇒ |a(i) - c(i)| < ε",
					ByArith())
				inside := d.Have(
					"the large set lies in the set where a is within ε of c",
					"{i:D | |a(i) - b(i)| < ε / &2} ∩ {i:D | |b(i) - c(i)| < ε / &2} ⊆ {i:D | |a(i) - c(i)| < ε}",
					BySets(triangle))
				d.Show(
					"which is large with it",
					By(ultra, meet, inside, ultrafilter.UltraOnDef))
			}))
	}),
})}

// UltraEqualDifference — along an ultrafilter, a sequence x that is on a large set the difference
// y − w of two sequences of known classes, those of b and c, has the class of the difference
// v = b − c: for a tolerance ε it lies within ε of v on the large set where it is y − w and where y
// and w lie within ε / 2 of b and c, by the triangle inequality.
var UltraEqualDifference = ultraEqualDifferenceThm{family.Add(registry.ProofEntry{
	Name: "UltraEqualDifference",
	Key:  "prop_43f9c2e8a95ed528",
	Reading: "Classes of real sequences along an ultrafilter subtract: if x is y − w on a " +
		"large set, y has the class of b and w that of c, then x has the class of v = b − c. The " +
		"large set carries only the identity for x; v is the difference of b and c at every index.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀x y w b c v:(D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | x(i) = y(i) - w(i)} ∈ U",
			"∀i:D. v(i) = b(i) - c(i)",
			"ultra_equal(U, y, b)",
			"ultra_equal(U, w, c)",
		},
		Conclusion: "ultra_equal(U, x, v)",
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		x, y, w, b, c, v *Arrow[D, Real],
		ultra, difference, identity, nearY, nearW Fact,
	) {
		a.Show(
			"x lies within every positive tolerance of v on a large set",
			Unfold(UltraEqualDef),
			Derive(func(d *Argument) {
				d.FixAs[Real]("ε")
				positive := d.Assume()
				halves := d.Have(
					"y and w lie within ε / 2 of b and c on large sets",
					"{i:D | |y(i) - b(i)| < ε / &2} ∈ U ∧ {i:D | |w(i) - c(i)| < ε / &2} ∈ U",
					ByArith(positive, nearY, nearW, UltraEqualDef))
				meet := d.Have(
					"so do both, where x is y − w, on one large set",
					"{i:D | x(i) = y(i) - w(i)} ∩ {i:D | |y(i) - b(i)| < ε / &2} ∩ {i:D | |w(i) - c(i)| < ε / &2} ∈ U",
					By(ultra, difference, halves, ultrafilter.UltraOnDef))
				triangle := d.Have(
					"there x lies within ε of v",
					"∀i:D. x(i) = y(i) - w(i) ∧ |y(i) - b(i)| < ε / &2 ∧ |w(i) - c(i)| < ε / &2 ⇒ |x(i) - v(i)| < ε",
					Derive(func(e *Argument) {
						i := e.FixAs[D]("i")
						near := e.Assume()
						e.Show(
							"by the triangle inequality, v(i) being b(i) − c(i)",
							ByArith(near, identity.At(i)))
					}))
				inside := d.Have(
					"the large set lies in the set where x is within ε of v",
					"{i:D | x(i) = y(i) - w(i)} ∩ {i:D | |y(i) - b(i)| < ε / &2} ∩ {i:D | |w(i) - c(i)| < ε / &2} ⊆ "+
						"{i:D | |x(i) - v(i)| < ε}",
					BySets(triangle))
				d.Show(
					"which is large with it",
					By(ultra, meet, inside, ultrafilter.UltraOnDef))
			}))
	}),
})}

// UltraBelowConstant — a constant that lies below another along an
// ultrafilter is at most it: were it above, the margin by which it exceeds the
// other would leave no index where the first comes within that margin of the
// second, and the empty set is not large.
var UltraBelowConstant = ultraBelowConstantThm{family.Add(registry.ProofEntry{
	Name: "UltraBelowConstant",
	Key:  "prop_c8d0c665999f64a7",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀x y:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_below(U, λi:D. x, λi:D. y)",
		},
		Conclusion: "x ≤ y",
	}, func(a *Argument, U *Expr[Set[Set[D]]], x, y *Expr[Real], ultra, below Fact) {
		above := a.SupposeNot()
		gap := a.Have(
			"x exceeds y",
			"&0 < x - y",
			ByArith(above))
		large := a.Have(
			"on a large set x is less than y plus that excess",
			"{i:D | x < y + (x - y)} ∈ U",
			By(gap, below, UltraBelowDef))
		never := a.Have(
			"y plus the excess is x itself",
			"¬(x < y + (x - y))",
			ByArith())
		empty := a.Have(
			"so the large set is empty",
			"{i:D | x < y + (x - y)} = ∅",
			BySets(never))
		a.Show(
			"the empty set is not large",
			By(ultra, empty, large, ultrafilter.UltraOnDef))
	}),
})}

// UltraLimitsBelow — two functions whose classes compare along an
// ultrafilter have limits that compare the same way: the limit of the first
// lies below the first, the first below the second and the second below its
// limit, and two constants in that order are in order.
var UltraLimitsBelow = ultraLimitsBelowThm{family.Add(registry.ProofEntry{
	Name: "UltraLimitsBelow",
	Key:  "prop_d195b31c53ee31f7",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀a b:(D → real). ∀x y:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_equal(U, a, λi:D. x)",
			"ultra_equal(U, b, λi:D. y)",
			"ultra_below(U, a, b)",
		},
		Conclusion: "x ≤ y",
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		a, b *Arrow[D, Real],
		x, y *Expr[Real],
		ultra, nearA, nearB, below Fact,
	) {
		lowX := arg.TermAs[Fun[D, Real]]("λi:D. x")
		highY := arg.TermAs[Fun[D, Real]]("λi:D. y")
		zero := arg.TermAs[Real]("&0")
		lower := arg.Have(
			"x lies below a",
			"ultra_below(U, λi:D. x, a)",
			By(ultra, nearA, UltraClassOrder.At(U, a, lowX, lowX, zero)))
		upper := arg.Have(
			"b lies below y",
			"ultra_below(U, b, λi:D. y)",
			By(ultra, nearB, UltraClassOrder.At(U, b, highY, highY, zero)))
		toB := arg.Have(
			"so x lies below b",
			"ultra_below(U, λi:D. x, b)",
			By(ultra, lower, below, UltraClassOrder.At(U, lowX, a, b, zero)))
		constants := arg.Have(
			"and below y",
			"ultra_below(U, λi:D. x, λi:D. y)",
			By(ultra, toB, upper, UltraClassOrder.At(U, lowX, b, highY, zero)))
		arg.Show(
			"two constants in that order are in order",
			By(ultra, constants, UltraBelowConstant))
	}),
})}

// UltraLimitUnique — a sequence has at most one constant class along an
// ultrafilter: were it of the classes of two different constants, it would
// lie within half their distance of each on a large set, the two large sets
// would meet, and no number lies within half the distance of both.
var UltraLimitUnique = ultraLimitUniqueThm{family.Add(registry.ProofEntry{
	Name: "UltraLimitUnique",
	Key:  "prop_a41bf598c51679fe",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀a:(D → real). ∀x y:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_equal(U, a, λi:D. x)",
			"ultra_equal(U, a, λi:D. y)",
		},
		Conclusion: "x = y",
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		a *Arrow[D, Real],
		x, y *Expr[Real],
		ultra, classX, classY Fact,
	) {
		apart := arg.SupposeNot()
		half := arg.Have(
			"half the distance between x and y is positive",
			"&0 < |x - y| / &2",
			ByArith(apart))
		aroundX := arg.Have(
			"on a large set a lies within it of x",
			"{i:D | |a(i) - x| < |x - y| / &2} ∈ U",
			By(half, classX, UltraEqualDef))
		aroundY := arg.Have(
			"and on a large set within it of y",
			"{i:D | |a(i) - y| < |x - y| / &2} ∈ U",
			By(half, classY, UltraEqualDef))
		never := arg.Have(
			"no number lies within half the distance of both x and y",
			"∀i:D. ¬(|a(i) - x| < |x - y| / &2 ∧ |a(i) - y| < |x - y| / &2)",
			ByArith())
		disjoint := arg.Have(
			"so the two large sets do not meet",
			"{i:D | |a(i) - x| < |x - y| / &2} ∩ {i:D | |a(i) - y| < |x - y| / &2} = ∅",
			BySets(never))
		arg.Show(
			"but the meet of two large sets is large, and the empty set is not",
			By(ultra, aroundX, aroundY, disjoint, ultrafilter.UltraOnDef))
	}),
})}
