package wire_geometry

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
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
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
		Abbrev: Abbrev{
			{Name: "disk", Text: "{p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 ≤ &1}"},
			{Name: "circle", Text: "{p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 = &1}"},
		},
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
		topology := a.Have(
			"the product topology on the plane is a topology",
			"is_topology(product_topology(real_topology, real_topology))",
			By(product_topology.ProductTopology.At(line, line), real_topology.RealTopology),
		)
		allPairs := a.Have(
			"every pair of reals lies in 𝕌 × 𝕌",
			"set_cross⟨A:real, B:real⟩(𝕌, 𝕌) = 𝕌",
			BySets(set_product.InCrossProjections.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]())),
		)
		whole := a.Have(
			"so the space of the product topology is the whole plane",
			"⋃product_topology(real_topology, real_topology) = 𝕌",
			By(allPairs, product_topology.ProductSpace.At(line, line), real_topology.RealSpace),
		)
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

// ConstrainedMaximum — a continuous real function on a space attains its maximum on the set cut
// out by continuous constraints F(j) ≤ 1, j ∈ J, once that set is inhabited and lies in a
// compact set: each constraint cuts out a closed set, so their intersection is a closed subset
// of a compact set, compact, and the extreme value theorem applies.
var ConstrainedMaximum = constrainedMaximumThm{family.Add(registry.ProofEntry{
	Name: "ConstrainedMaximum",
	Key:  "prop_44ede8eb2c70de57",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀J:set(B). ∀F:(B → A → real). ∀f:(A → real). ∀K:set(A). ∀p:A.",
		Hypotheses: []string{
			"is_topology(T)",
			"⋃T = 𝕌",
			"∀j:B. j ∈ J ⇒ continuous_map(T, real_topology, F(j))",
			"continuous_map(T, real_topology, f)",
			"compact_in(K)",
			"∀x:A. (∀j:B. j ∈ J ⇒ F(j, x) ≤ &1) ⇒ x ∈ K",
			"∀j:B. j ∈ J ⇒ F(j, p) ≤ &1",
		},
		Conclusion: "∃u:A. " +
			"    (∀j:B. j ∈ J ⇒ F(j, u) ≤ &1) ∧ (∀v:A. (∀j:B. j ∈ J ⇒ F(j, v) ≤ &1) ⇒ f(v) ≤ f(u))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		J *Expr[Set[B]],
		F *Arrow2[B, A, Real],
		f *Arrow[A, Real],
		K *Expr[Set[A]],
		p *Expr[A],
		topology, whole, constraintsContinuous, objectiveContinuous, compactK, insideK, feasible Fact,
	) {
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		feasibleSet := a.TermAs[Set[A]]("{x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1}")
		eachClosed := a.Have(
			"each constraint F(j) ≤ 1 cuts out a closed set",
			"∀j:B. j ∈ J ⇒ closed_in(T, (λj:B. {x:A | x ∈ ⋃T ∧ F(j, x) ≤ &1})(j))",
			Derive(func(b *Argument) {
				b.FixAs[B]("j")
				inJ := b.Assume()
				one := b.Have(
					"the constant 1 is continuous on T",
					"continuous_map(T, real_topology, λx:A. &1)",
					By(
						topology,
						continuous.Constant.At(T, line, b.TermAs[Real]("&1")),
						real_topology.RealSpace,
						set_basic.InUniv),
				)
				b.Show(
					"a sublevel set of a continuous function is closed",
					By(
						topology,
						constraintsContinuous,
						inJ,
						one,
						real_valued.ClosedWhereLessEq.At(
							T, b.TermAs[Fun[A, Real]]("F(j)"), b.TermAs[Fun[A, Real]]("λx:A. &1"))),
				)
			}),
		)
		allClosed := a.Have(
			"so is the set where all of them hold, an intersection of closed sets",
			"closed_in(T, {x:A | ∀j:B. j ∈ J ⇒ x ∈ (λj:B. {x:A | x ∈ ⋃T ∧ F(j, x) ≤ &1})(j)})",
			By(
				topology,
				eachClosed,
				whole,
				topological_space.IndexedIntersClosedWhole.At(
					T,
					J,
					a.TermAs[Fun2[B, A, Bool]]("λj:B. {x:A | x ∈ ⋃T ∧ F(j, x) ≤ &1}"))),
		)
		sameSet := a.Have(
			"every point lies in the space, so that set is the feasible set",
			"{x:A | ∀j:B. j ∈ J ⇒ x ∈ (λj:B. {x:A | x ∈ ⋃T ∧ F(j, x) ≤ &1})(j)} = "+
				"{x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1}",
			BySets(whole),
		)
		closed := a.Have(
			"the feasible set is closed",
			"closed_in(T, {x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1})",
			By(sameSet, allClosed),
		)
		inside := a.Have(
			"and lies in K",
			"{x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1} ⊆ K",
			BySets(insideK),
		)
		compactSet := a.Have(
			"so it is compact, a closed subset of the compact K",
			"compact_in(T, {x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1})",
			By(closed, compactK, inside, compact.ClosedSubsetCompact.At(T, K, feasibleSet)),
		)
		inhabited := a.Have(
			"it holds p, so it is not empty",
			"{x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1} ≠ ∅",
			BySets(feasible),
		)
		attained := a.Have(
			"f attains its maximum on the compact feasible set",
			"∃u:A. "+
				"    u ∈ {x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1} ∧ "+
				"    (∀v:A. v ∈ {x:A | ∀j:B. j ∈ J ⇒ F(j, x) ≤ &1} ⇒ f(v) ≤ f(u))",
			By(
				inhabited,
				compactSet,
				objectiveContinuous,
				real_valued.ContinuousCompactMaximum.At(T, f, feasibleSet),
			),
		)
		a.Show(
			"membership in the feasible set is the constraints",
			BySets(attained),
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
			"continuous_map(product_topology(real_topology, real_topology), " +
				"    real_topology, " +
				"    λp:prod(real, real). N(fst(p), snd(p)))",
		},
		Conclusion: "continuous_map(product_topology(real_topology, real_topology), " +
			"    real_topology, " +
			"    λp:prod(real, real). N(a * fst(p) + b * snd(p), c * fst(p) + d * snd(p)))",
	}, func(arg *Argument, N *Arrow2[Real, Real, Real], continuity Fact, a, b, c, d *Expr[Real]) {
		line := arg.TermAs[Set[Set[Real]]]("real_topology")
		plane := arg.TermAs[Set[Set[Prod[Real, Real]]]]("product_topology(real_topology, real_topology)")
		linear := arg.TermAs[Fun[Prod[Real, Real], Prod[Real, Real]]](
			"λp:prod(real, real). (a * fst(p) + b * snd(p), c * fst(p) + d * snd(p))")
		topology := arg.Have(
			"the product topology on the plane is a topology",
			"is_topology(product_topology(real_topology, real_topology))",
			By(product_topology.ProductTopology.At(line, line), real_topology.RealTopology),
		)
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
