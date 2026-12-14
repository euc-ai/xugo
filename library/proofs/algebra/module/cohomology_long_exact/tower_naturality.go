package cohomology_long_exact

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// CochainTowerMapDef — a morphism of towers of cochain complexes consists
// of cochain maps on the foot, the quotients and the middle complexes
// commuting with the inclusions and projections on each term.
var CochainTowerMapDef = cochainTowerMapDefThm{family.Define(registry.DefEntry{
	Name:  "CochainTowerMapDef",
	Key:   "prop_f09c01320be6aa94",
	Const: "cochain_tower_map",
	Type: "ring_ops(A) → " +
		"complex_ops(A, E) → " +
		"(num → complex_ops(A, B)) → " +
		"(num → complex_ops(A, B)) → " +
		"(num → num → B → B) → " +
		"(num → num → B → B) → " +
		"(num → E → B) → " +
		"complex_ops(A, C) → " +
		"(num → complex_ops(A, D)) → " +
		"(num → complex_ops(A, D)) → " +
		"(num → num → D → D) → " +
		"(num → num → D → D) → " +
		"(num → C → D) → " +
		"(num → E → C) → " +
		"(num → num → B → D) → " +
		"(num → num → B → D) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀F:complex_ops(A, E). " +
			"∀Z G:(num → complex_ops(A, B)). " +
			"∀i p:(num → num → B → B). " +
			"∀ι:(num → E → B). " +
			"∀F':complex_ops(A, C). " +
			"∀Z' G':(num → complex_ops(A, D)). " +
			"∀i' p':(num → num → D → D). " +
			"∀ι':(num → C → D). " +
			"∀α:(num → E → C). " +
			"∀β γ:(num → num → B → D). " +
			"    cochain_tower_map(R, F, Z, G, i, p, ι, F', Z', G', i', p', ι', α, β, γ) ⇔ " +
			"    cochain_map(R, F, F', α) ∧ " +
			"    (∀k:num. 0 < k ⇒ cochain_map(R, Z(k), Z'(k), β(k))) ∧ " +
			"    (∀k:num. cochain_map(R, G(k), G'(k), γ(k))) ∧ " +
			"    (∀k m:num. ∀x:B. 0 < k ∧ x ∈ Z(k).terms(m) ⇒ γ(k)(m)(i(k)(m)(x)) = i'(k)(m)(β(k)(m)(x))) ∧ " +
			"    (∀k m:num. ∀y:B. y ∈ G(k).terms(m) ⇒ β(k + 1)(m)(p(k)(m)(y)) = p'(k)(m)(γ(k)(m)(y))) ∧ " +
			"    (∀m:num. ∀x:E. x ∈ F.terms(m) ⇒ γ(0)(m)(ι(m)(x)) = ι'(m)(α(m)(x)))",
	},
	Reading: "The foot F → G(0) → Z(1) uses ι and p(0). Any projection at the " +
		"foot may be chosen as p(0), since the higher rows use p only at positive " +
		"indices. The maps β and the inclusion squares for i start at row one. Neither " +
		"Z(0) nor i(0) is used. Short exactness of the rows is a separate hypothesis.",
})}

// CoconnectingTowerNaturality — a map of towers of short exact sequences of
// cochain complexes commutes with the connecting maps down the tower. The
// foot gives the first square, and each higher row gives the square before
// the induction hypothesis one degree higher.
var CoconnectingTowerNaturality = coconnectingTowerNaturalityThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingTowerNaturality",
	Key:  "prop_9a01c081ecb3b1f1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀F:complex_ops(A, E). " +
			"∀Z G:(num → complex_ops(A, B)). " +
			"∀i p:(num → num → B → B). " +
			"∀ι:(num → E → B). " +
			"∀F':complex_ops(A, C). " +
			"∀Z' G':(num → complex_ops(A, D)). " +
			"∀i' p':(num → num → D → D). " +
			"∀ι':(num → C → D). " +
			"∀α:(num → E → C). " +
			"∀β γ:(num → num → B → D). " +
			"∀n:num. " +
			"∀s:set(B).",
		Hypotheses: []string{
			"∀k:num. 0 < k ⇒ short_exact_cochain_complexes(R, Z(k), G(k), Z(k + 1), i(k), p(k))",
			"short_exact_cochain_complexes(R, F, G(0), Z(1), ι, p(0))",
			"∀k:num. 0 < k ⇒ short_exact_cochain_complexes(R, Z'(k), G'(k), Z'(k + 1), i'(k), p'(k))",
			"short_exact_cochain_complexes(R, F', G'(0), Z'(1), ι', p'(0))",
			"cochain_tower_map(R, F, Z, G, i, p, ι, F', Z', G', i', p', ι', α, β, γ)",
			"s ∈ cohomology(Z(n + 1), 0)",
		},
		Conclusion: "cohomology_map(F', α, n + 1, coconnecting_tower(F, Z, G, i, p, ι, n, 0, s)) = " +
			"coconnecting_tower(F', Z', G', i', p', ι', n, 0, cohomology_map(Z'(n + 1), β(n + 1), 0, s))",
		Abbrev: Abbrev{
			{Name: "δ", Text: "coconnecting_hom(Z(j + 1), G(j + 1), i(j + 1), p(j + 1), r)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		F *Expr[ComplexOps[A, E]],
		_, _ *Arrow[Nat, ComplexOps[A, B]],
		_, _ *Expr[Fun3[Nat, Nat, B, B]],
		ι *Arrow2[Nat, E, B],
		FPrime *Expr[ComplexOps[A, C]],
		_, _ *Arrow[Nat, ComplexOps[A, D]],
		_, _ *Expr[Fun3[Nat, Nat, D, D]],
		ιPrime *Arrow2[Nat, C, D],
		α *Arrow2[Nat, E, C],
		_, _ *Expr[Fun3[Nat, Nat, B, D]],
		n *Expr[Nat],
		s *Expr[Set[B]],
		rows, foot, rowsPrime, footPrime Fact,
		towerMap, sClass Fact,
	) {
		maps := a.Conjuncts(
			a.Unfolded(towerMap, CochainTowerMapDef),
			"α acts on the foot",
			"β acts on the quotients from row one on",
			"γ acts on every middle complex",
			"the higher inclusion squares commute",
			"all the projection squares commute",
			"the inclusion square at the foot commutes")
		footMap, quotientMaps, middleMaps := maps[0], maps[1], maps[2]
		inclusions, projections, footInclusion := maps[3], maps[4], maps[5]
		zero, one := a.TermAs[Nat]("0"), a.TermAs[Nat]("1")
		sourceTower := CoconnectingTowerDef.Inst(
			TypeBinder.BindA[A](), TypeBinder.BindE[E](), TypeBinder.BindB[B]())
		targetTower := CoconnectingTowerDef.Inst(
			TypeBinder.BindA[A](), TypeBinder.BindE[C](), TypeBinder.BindB[D]())
		commutes := a.Have(
			"the towers commute with the maps on cohomology in every initial degree",
			Statement{
				Binders:    "∀j r:num. ∀u:set(B).",
				Hypotheses: []string{"u ∈ cohomology(Z(j + 1), r)"},
				Conclusion: "cohomology_map(F', α, r + j + 1, coconnecting_tower(F, Z, G, i, p, ι, j, r, u)) = " +
					"coconnecting_tower(F', Z', G', i', p', ι', j, r, cohomology_map(Z'(j + 1), β(j + 1), r, u))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Induct(j)
				b.Base(
					"at height zero the towers are the connecting maps at the feet",
					func(c *Argument) {
						r, u := c.FixAs[Nat]("r"), c.FixAs[Set[B]]("u")
						uClass := c.Assume()
						quotientMap := c.Have(
							"the vertical map on the foot's quotient is a cochain map",
							"cochain_map(R, Z(1), Z'(1), β(1))",
							ByArith(quotientMaps.At(one)))
						c.Show(
							"the map of the feet commutes with their connecting maps",
							Simp(Fwd(sourceTower), Fwd(targetTower), Fwd(nat_arith.AddZero), Fwd(nat_arith.AddLeftZeroClause)),
							By(
								foot,
								footPrime,
								footMap,
								middleMaps.At(zero),
								quotientMap,
								footInclusion,
								projections.At(zero),
								uClass,
								CoconnectingNaturality.At(
									R,
									F,
									c.TermAs[ComplexOps[A, B]]("G(0)"),
									c.TermAs[ComplexOps[A, B]]("Z(1)"),
									ι,
									c.TermAs[Fun2[Nat, B, B]]("p(0)"),
									FPrime,
									c.TermAs[ComplexOps[A, D]]("G'(0)"),
									c.TermAs[ComplexOps[A, D]]("Z'(1)"),
									ιPrime,
									c.TermAs[Fun2[Nat, D, D]]("p'(0)"),
									α,
									c.TermAs[Fun2[Nat, B, D]]("γ(0)"),
									c.TermAs[Fun2[Nat, B, D]]("β(1)"),
									r,
									u),
								nat_arith.AddLeftZeroClause.At(one)))
					})
				b.Step(
					"at height j + 1 each tower passes through its top row and continues one degree higher",
					func(c *Argument, below Fact) {
						r, u := c.FixAs[Nat]("r"), c.FixAs[Set[B]]("u")
						uClass := c.Simplified(c.Assume(), Fwd(nat_arith.Add1))
						next, above, up := c.TermAs[Nat]("j + 1"), c.TermAs[Nat]("j + 1 + 1"), c.TermAs[Nat]("r + 1")
						sub, quotient := c.TermAs[ComplexOps[A, B]]("Z(j + 1)"), c.TermAs[ComplexOps[A, B]]("Z(j + 1 + 1)")
						row := c.Have(
							"the source row at j + 1 is short exact",
							"short_exact_cochain_complexes(R, Z(j + 1), G(j + 1), Z(j + 1 + 1), i(j + 1), p(j + 1))",
							ByArith(rows.At(next)))
						connecting := c.Have(
							"the connecting map of this row is a homomorphism on cohomology",
							"module_homomorphism(R, "+
								"    cohomology_module(Z(j + 1 + 1), r), "+
								"    cohomology_module(Z(j + 1), r + 1), "+
								"    «δ»)",
							By(CoconnectingHom.Read(row).At(r)))
						imageClass := c.Have(
							"the connecting image of u gives a class for the shorter tower",
							"«δ»(u) ∈ cohomology(Z(j + 1), r + 1)",
							By(
								uClass,
								module_homomorphism.HomIn.Read(connecting).AsFact().At(u),
								cochain_complex.CohomologyClassCarrier.At(quotient, r),
								cochain_complex.CohomologyClassCarrier.At(sub, up)))
						positive := c.Have(
							"the two quotient maps used at this row have positive indices",
							"0 < j + 1 ∧ 0 < j + 1 + 1",
							ByArith())
						square := c.Have(
							"the map of row j + 1 commutes with the connecting maps out of degree r",
							"cohomology_map(Z'(j + 1), β(j + 1), r + 1, «δ»(u)) = "+
								"coconnecting_hom(Z'(j + 1), "+
								"    G'(j + 1), "+
								"    i'(j + 1), "+
								"    p'(j + 1), "+
								"    r, "+
								"    cohomology_map(Z'(j + 1 + 1), β(j + 1 + 1), r, u))",
							By(
								row,
								rowsPrime.At(next),
								quotientMaps.At(next),
								middleMaps.At(next),
								quotientMaps.At(above),
								inclusions.At(next),
								projections.At(next),
								uClass,
								positive,
								CoconnectingNaturality.At(
									R,
									sub,
									c.TermAs[ComplexOps[A, B]]("G(j + 1)"),
									quotient,
									c.TermAs[Fun2[Nat, B, B]]("i(j + 1)"),
									c.TermAs[Fun2[Nat, B, B]]("p(j + 1)"),
									c.TermAs[ComplexOps[A, D]]("Z'(j + 1)"),
									c.TermAs[ComplexOps[A, D]]("G'(j + 1)"),
									c.TermAs[ComplexOps[A, D]]("Z'(j + 1 + 1)"),
									c.TermAs[Fun2[Nat, D, D]]("i'(j + 1)"),
									c.TermAs[Fun2[Nat, D, D]]("p'(j + 1)"),
									c.TermAs[Fun2[Nat, B, D]]("β(j + 1)"),
									c.TermAs[Fun2[Nat, B, D]]("γ(j + 1)"),
									c.TermAs[Fun2[Nat, B, D]]("β(j + 1 + 1)"),
									r,
									u)))
						degree := c.Have(
							"the shorter tower starting one degree higher reaches the same degree of the foot",
							"r + (j + 1) + 1 = r + 1 + j + 1",
							ByArith())
						c.Show(
							"after the connecting square, the induction hypothesis applies to the connecting image of u",
							Simp(Fwd(sourceTower), Fwd(targetTower)),
							Simp(Fwd(nat_arith.Add1)),
							Simp(Fwd(degree), Rev(square)),
							By(below.At(up, c.TermAs[Set[B]]("«δ»(u)")), imageClass))
					})
			}))
		a.Show(
			"take the initial degree to be zero",
			By(commutes.At(n, zero, s), sClass, nat_arith.AddLeftZeroClause.At(n)))
	}),
})}
