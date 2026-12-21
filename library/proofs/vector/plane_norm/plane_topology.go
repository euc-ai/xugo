package plane_norm

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitDiskCompact — the closed unit disk and the unit circle are compact in the plane: the disk
// is closed, a sublevel set of the continuous squared length, and lies in the compact square
// [−1, 1] × [−1, 1]; the circle is the disk cut by the closed set where the squared length is
// at least 1.
var UnitDiskCompact = unitDiskCompactThm{family.Add(registry.ProofEntry{
	Name: "UnitDiskCompact",
	Key:  "prop_5dd682fdc2f4e704",
	Build: family.Theorem(Statement{
		Conclusion: "compact_in(product_topology(real_topology, real_topology), «disk») ∧ " +
			"compact_in(product_topology(real_topology, real_topology), «circle»)",
	}, func(a *Argument) {
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		plane := a.TermAs[Set[Set[Prod[Real, Real]]]]("product_topology(real_topology, real_topology)")
		first := a.TermAs[Fun[Prod[Real, Real], Real]]("fst")
		second := a.TermAs[Fun[Prod[Real, Real], Real]]("snd")
		squaredLength := a.TermAs[Fun[Prod[Real, Real], Real]](
			"λp:prod(real, real). fst(p) * fst(p) + snd(p) * snd(p)")
		unitLevel := a.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). &1")
		side := a.TermAs[Set[Real]]("⟦-&1, &1⟧")
		square := a.TermAs[Set[Prod[Real, Real]]]("set_cross(⟦-&1, &1⟧, ⟦-&1, &1⟧)")
		outside := a.TermAs[Set[Prod[Real, Real]]]("{p:prod(real, real) | &1 ≤ fst(p) ^ 2 + snd(p) ^ 2}")
		space := a.Conjuncts(
			real_topology.PlaneTopologyWhole,
			"the product topology on the plane is a topology",
			"whose space is the whole plane")
		topology, whole := space[0], space[1]
		firstSquare := a.Have(
			"the square of the first coordinate is continuous",
			"continuous_map(product_topology(real_topology, real_topology), "+
				"    real_topology, "+
				"    λp:prod(real, real). fst(p) * fst(p))",
			By(
				topology,
				product_topology.FstContinuous.At(line, line),
				real_valued.ContinuousRealMul.At(plane, first, first)),
		)
		secondSquare := a.Have(
			"and so is the square of the second",
			"continuous_map(product_topology(real_topology, real_topology), "+
				"    real_topology, "+
				"    λp:prod(real, real). snd(p) * snd(p))",
			By(
				topology,
				product_topology.SndContinuous.At(line, line),
				real_valued.ContinuousRealMul.At(plane, second, second)),
		)
		lengthContinuous := a.Have(
			"so the squared length is continuous",
			"continuous_map(product_topology(real_topology, real_topology), "+
				"    real_topology, "+
				"    λp:prod(real, real). fst(p) * fst(p) + snd(p) * snd(p))",
			By(
				topology,
				firstSquare,
				secondSquare,
				real_valued.ContinuousRealAdd.At(
					plane,
					a.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). fst(p) * fst(p)"),
					a.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). snd(p) * snd(p)"))),
		)
		oneContinuous := a.Have(
			"as is the constant 1",
			"continuous_map(product_topology(real_topology, real_topology), "+
				"    real_topology, "+
				"    λp:prod(real, real). &1)",
			By(topology, real_valued.ContinuousRealConstant.At(plane, a.TermAs[Real]("&1"))),
		)
		diskLevel := a.Have(
			"the disk is where the squared length is at most 1",
			"{p:prod(real, real) | "+
				"    p ∈ ⋃product_topology(real_topology, real_topology) ∧ "+
				"    (λp:prod(real, real). fst(p) * fst(p) + snd(p) * snd(p))(p) ≤ "+
				"    (λp:prod(real, real). &1)(p)} = "+
				"«disk»",
			BySets(whole, real_pow.PowTwo),
		)
		diskClosed := a.Have(
			"so the disk is closed",
			"closed_in(product_topology(real_topology, real_topology), «disk»)",
			By(
				topology,
				diskLevel,
				oneContinuous,
				lengthContinuous,
				real_valued.ClosedWhereLessEq.At(plane, squaredLength, unitLevel)),
		)
		outsideLevel := a.Have(
			"the complement of the open disk is where the squared length is at least 1",
			"{p:prod(real, real) | "+
				"    p ∈ ⋃product_topology(real_topology, real_topology) ∧ "+
				"    (λp:prod(real, real). &1)(p) ≤ "+
				"    (λp:prod(real, real). fst(p) * fst(p) + snd(p) * snd(p))(p)} = "+
				"{p:prod(real, real) | &1 ≤ fst(p) ^ 2 + snd(p) ^ 2}",
			BySets(whole, real_pow.PowTwo),
		)
		outsideClosed := a.Have(
			"so it is closed too",
			"closed_in(product_topology(real_topology, real_topology), "+
				"    {p:prod(real, real) | &1 ≤ fst(p) ^ 2 + snd(p) ^ 2})",
			By(
				topology,
				outsideLevel,
				oneContinuous,
				lengthContinuous,
				real_valued.ClosedWhereLessEq.At(plane, unitLevel, squaredLength)),
		)
		squareCompact := a.Have(
			"the square [−1, 1] × [−1, 1] is compact, a product of compact intervals",
			"compact_in(product_topology(real_topology, real_topology), set_cross(⟦-&1, &1⟧, ⟦-&1, &1⟧))",
			By(
				product_topology.CompactProduct.At(line, line, side, side),
				real_topology.RealTopology,
				real_topology.ClosedIntervalCompact.At(a.TermAs[Real]("-&1"), a.TermAs[Real]("&1"))),
		)
		inSquare := a.Have(
			"the disk lies in the square, each coordinate of a point of the disk being at most 1 in size",
			"«disk» ⊆ set_cross(⟦-&1, &1⟧, ⟦-&1, &1⟧)",
			Unfold(set_basic.SubsetDef),
			Derive(func(b *Argument) {
				x := b.FixAs[Prod[Real, Real]]("x")
				inDisk := b.Assume()
				one := b.TermAs[Real]("&1")
				minusOne := b.TermAs[Real]("-&1")
				x1 := b.TermAs[Real]("fst(x)")
				x2 := b.TermAs[Real]("snd(x)")
				length := b.Have(
					"the squared length of x is at most 1",
					"fst(x) ^ 2 + snd(x) ^ 2 ≤ &1",
					BySets(inDisk),
				)
				firstIn := b.Have(
					"so fst(x)² ≤ 1 and fst(x) lies in [−1, 1]",
					"fst(x) ∈ ⟦-&1, &1⟧",
					ByArith(
						length,
						real_pow.PowTwoNonneg.At(x2),
						real_pow.AbsLessEqIffPowTwoLessEq.At(x1, one),
						real_sgn_abs.AbsOfOne,
						real_sgn_abs.AbsBounds.At(x1, one),
						real_topology.ClosedIntervalMembership.At(x1, minusOne, one)),
				)
				secondIn := b.Have(
					"and so does snd(x)",
					"snd(x) ∈ ⟦-&1, &1⟧",
					ByArith(
						length,
						real_pow.PowTwoNonneg.At(x1),
						real_pow.AbsLessEqIffPowTwoLessEq.At(x2, one),
						real_sgn_abs.AbsOfOne,
						real_sgn_abs.AbsBounds.At(x2, one),
						real_topology.ClosedIntervalMembership.At(x2, minusOne, one)),
				)
				b.Show(
					"both coordinates of x lie in [−1, 1]",
					By(firstIn, secondIn, set_product.InCrossProjections.At(side, side, x)),
				)
			}),
		)
		diskCompact := a.Have(
			"the disk is compact, a closed subset of the compact square",
			"compact_in(product_topology(real_topology, real_topology), «disk»)",
			By(
				diskClosed,
				squareCompact,
				inSquare,
				compact.ClosedSubsetCompact.At(plane, square, a.TermAs[Set[Prod[Real, Real]]]("«disk»"))),
		)
		circleCut := a.Have(
			"the circle is the disk cut by the closed set where the squared length is at least 1",
			"«circle» = «disk» ∩ {p:prod(real, real) | &1 ≤ fst(p) ^ 2 + snd(p) ^ 2}",
			BySets(real_construction.LessEqAntisym),
		)
		a.Show(
			"so the circle is compact, a closed subset of the compact disk",
			By(
				circleCut,
				outsideClosed,
				diskCompact,
				compact.CompactInterClosed.At(plane, a.TermAs[Set[Prod[Real, Real]]]("«disk»"), outside),
			),
		)
	}),
})}

// LinearChangeContinuous — a continuous function on the plane stays continuous after a linear
// change of coordinates: each row a·fst + b·snd is continuous, so the map (x, y) ↦ (a·x + b·y,
// c·x + d·y) is, and N is composed with it.
var LinearChangeContinuous = linearChangeContinuousThm{family.Add(registry.ProofEntry{
	Name: "LinearChangeContinuous",
	Key:  "prop_ceaabb54e3dffac8",
	Build: family.Theorem(Statement{
		Binders: "∀N:(real → real → real). ∀a b c d:real.",
		Hypotheses: []string{
			"«continuousN»",
		},
		Conclusion: "continuous_map(product_topology(real_topology, real_topology), " +
			"    real_topology, " +
			"    λp:prod(real, real). N(a * fst(p) + b * snd(p), c * fst(p) + d * snd(p)))",
	}, func(arg *Argument, N *Arrow2[Real, Real, Real], continuity Fact, a, b, c, d *Expr[Real]) {
		line := arg.TermAs[Set[Set[Real]]]("real_topology")
		plane := arg.TermAs[Set[Set[Prod[Real, Real]]]]("product_topology(real_topology, real_topology)")
		linear := arg.TermAs[Fun[Prod[Real, Real], Prod[Real, Real]]](
			"λp:prod(real, real). (a * fst(p) + b * snd(p), c * fst(p) + d * snd(p))")
		topology := arg.Conjuncts(
			real_topology.PlaneTopologyWhole,
			"the product topology on the plane is a topology",
			"whose space is the whole plane")[0]
		firstRow := arg.Have(
			"the first row a·fst + b·snd is continuous, a sum of constant multiples of the coordinates",
			"continuous_map(product_topology(real_topology, real_topology), "+
				"    real_topology, "+
				"    λp:prod(real, real). a * fst(p) + b * snd(p))",
			By(
				topology,
				real_valued.ContinuousRealAdd.At(
					plane,
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). a * fst(p)"),
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). b * snd(p)")),
				real_valued.ContinuousRealMul.At(
					plane,
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). a"),
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). fst(p)")),
				real_valued.ContinuousRealConstant.At(plane, a),
				product_topology.FstContinuous.At(line, line),
				real_valued.ContinuousRealMul.At(
					plane,
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). b"),
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). snd(p)")),
				real_valued.ContinuousRealConstant.At(plane, b),
				product_topology.SndContinuous.At(line, line),
			),
		)
		secondRow := arg.Have(
			"and so is the second row c·fst + d·snd",
			"continuous_map(product_topology(real_topology, real_topology), "+
				"    real_topology, "+
				"    λp:prod(real, real). c * fst(p) + d * snd(p))",
			By(
				topology,
				real_valued.ContinuousRealAdd.At(
					plane,
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). c * fst(p)"),
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). d * snd(p)")),
				real_valued.ContinuousRealMul.At(
					plane,
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). c"),
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). fst(p)")),
				real_valued.ContinuousRealConstant.At(plane, c),
				product_topology.FstContinuous.At(line, line),
				real_valued.ContinuousRealMul.At(
					plane,
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). d"),
					arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). snd(p)")),
				real_valued.ContinuousRealConstant.At(plane, d),
				product_topology.SndContinuous.At(line, line),
			),
		)
		linearContinuous := arg.Have(
			"so the linear map is continuous, its two coordinates being continuous",
			"continuous_map(product_topology(real_topology, real_topology), "+
				"    product_topology(real_topology, real_topology), "+
				"    λp:prod(real, real). (a * fst(p) + b * snd(p), c * fst(p) + d * snd(p)))",
			By(
				topology,
				firstRow,
				secondRow,
				product_topology.PairedContinuousIff.At(plane, line, line, linear),
				pairs.Fst,
				pairs.Snd),
		)
		normMap := arg.TermAs[Fun[Prod[Real, Real], Real]]("λp:prod(real, real). N(fst(p), snd(p))")
		arg.Show(
			"N composed with a continuous map is continuous",
			By(
				continuity,
				continuous.Compose.Read(linearContinuous).At(line, normMap),
				functions.ComposeApply.At(normMap, linear),
				pairs.Fst,
				pairs.Snd),
		)
	}),
})}
