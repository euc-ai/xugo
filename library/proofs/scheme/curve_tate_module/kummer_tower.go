package curve_tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/kummer_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricKummerTower — the Kummer classes of the levels l^j of the geometric curve, read as modules over
// the integers, form a tower under the transitions: every level is an abelian group, and the transition
// from the level l · l^j = l^(j+1) is a homomorphism, so it is linear between the integer modules.
var GeometricKummerTower = geometricKummerTowerThm{family.Add(registry.ProofEntry{
	Name: "GeometricKummerTower",
	Key:  "prop_3597486c513e509b",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). ∀l:num. "+
			"    tower(int_ring, "+
			"        λj:num. group_integer_module(«geometricKummer»(l ^ j)), "+
			"        λj:num. «geometricKummerTransition»(l ^ j, l))",
		func(a *Argument, x Fact, l *Expr[Nat]) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, K, k, A0, A1, A01, t :=
				curveX.Ambient,
				curveX.Functions,
				curveX.Constants,
				curveX.Chart0,
				curveX.Chart1,
				curveX.Overlap,
				curveX.Coordinate
			geometric := a.Conjuncts(
				GroupPremises(
					curveX.Subfield,
					curveX.Smooth,
					geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
				"the geometric function field is a subfield of M",
				"a field under the operations of M",
				"its charts present a curve over the line",
				"its overlap lies in it",
				"and its charts are biaffine")
			geomField, overlapIn, biaffine := geometric[1], geometric[3], geometric[4]
			ringG := field.RestrictFieldRing.At(
				a.TermAs[FieldOps[A]]("X.ambient"), a.TermAs[Set[A]]("«geometricField»"))
			C0 := a.TermAs[Set[A]]("«geometricChart0»")
			C1 := a.TermAs[Set[A]]("«geometricChart1»")
			C01 := a.TermAs[Set[A]]("«geometricOverlap»")
			abelian := a.Have(
				"every level is an abelian group",
				"∀j:num. abelian_group_on(«geometricKummer»(l ^ j))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Show(
						"the Kummer classes of a biaffine pair form an abelian group",
						By(
							ringG,
							overlapIn,
							biaffine,
							kummer_pair.KummerClassGroup.Read(geomField).AsFact().At(
								C0, C1, C01, t, b.TermAs[Nat]("l ^ j"))))
				}))
			transition := a.Have(
				"each transition is a homomorphism from the level above",
				"∀j:num. "+
					"    group_homomorphism(«geometricKummer»(l ^ (j + 1)), "+
					"        «geometricKummer»(l ^ j), "+
					"        «geometricKummerTransition»(l ^ j, l))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Show(
						"the level above l^j is l · l^j, and the Kummer transition from it is a homomorphism",
						By(
							nat_arith.NatPow,
							nat_arith.Add1,
							ringG,
							overlapIn,
							biaffine,
							kummer_pair.KummerTransition.Read(geomField).AsFact().At(
								C0, C1, C01, t, b.TermAs[Nat]("l ^ j"), l)))
				}))
			a.Show(
				"a homomorphism of abelian groups is linear between their integer modules",
				By(
					abelian,
					transition,
					derived_limit.TowerDef,
					tate_module.GroupIntegerModuleOn,
					tate_module.GroupIntegerModuleHom))
		}),
})}
