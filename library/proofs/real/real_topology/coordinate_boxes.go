// coordinate_boxes.go — the closed ray of the reals at most zero, a closed
// interval as a subspace of the line, the compact boxes of the power of
// the line — the functions lying between two bounds coordinate by
// coordinate, at every index, or at each index of a set and fixed off it —
// and the plane, the product of two lines, whose space is every pair.

package real_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// NonpositiveClosed — the reals at most zero form a closed set: a positive
// real x keeps its distance-x neighbourhood positive.
var NonpositiveClosed = nonpositiveClosedThm{family.Add(registry.ProofEntry{
	Name: "NonpositiveClosed",
	Key:  "prop_5aec0e37ea879625",
	Build: family.Theorem("closed_in(real_topology, {x:real | x ≤ &0})", func(a *Argument) {
		complementOpen := a.Have(
			"each point outside the ray has a neighbourhood outside it",
			"∀x:real. x ∉ {s:real | s ≤ &0} ⇒ ∃δ:real. &0 < δ ∧ (∀y:real. |y - x| < δ ⇒ y ∉ {s:real | s ≤ &0})",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				outside := b.Assume()
				notBelow := b.Have(
					"x is not at most zero",
					"¬(x ≤ &0)",
					BySets(outside))
				positive := b.Have(
					"so x is positive",
					"&0 < x",
					ByArith(notBelow))
				b.Take(x)
				b.Show(
					"the radius x works",
					SplitConj(
						Case(
							"the radius is positive",
							By(positive)),
						Case(
							"a point within x of x is positive",
							Derive(func(c *Argument) {
								y := c.FixAs[Real]("y")
								near := c.Assume()
								yPositive := c.Have(
									"y is positive",
									"&0 < y",
									ByArith(near, real_sgn_abs.AbsBetween.At(x, y, x)))
								c.Show(
									"so y is not at most zero",
									BySets(yPositive, real_order_ring.NotLessEq.At(c.TermAs[Real]("&0"), y)))
							})),
					))
			}))
		a.Show(
			"a set of reals is closed when its complement is open",
			By(complementOpen, ClosedIff.At(a.TermAs[Set[Real]]("{x:real | x ≤ &0}"))))
	}),
})}

// ClosedIntervalSubspace — a closed interval, as a subspace of the line,
// has the interval as its points, is compact, and includes continuously
// into the line.
var ClosedIntervalSubspace = closedIntervalSubspaceThm{family.Add(registry.ProofEntry{
	Name: "ClosedIntervalSubspace",
	Key:  "prop_691f9edfb955cd09",
	Build: family.Theorem("∀l h:real. "+
		"    ⋃subtopology(real_topology, ⟦l, h⟧) = ⟦l, h⟧ ∧ "+
		"    compact_in(subtopology(real_topology, ⟦l, h⟧), ⋃subtopology(real_topology, ⟦l, h⟧)) ∧ "+
		"    continuous_map(subtopology(real_topology, ⟦l, h⟧), real_topology, identity_map)", func(
		a *Argument,
		l, h *Expr[Real],
	) {
		realTopology := a.TermAs[Set[Set[Real]]]("real_topology")
		interval := a.TermAs[Set[Real]]("⟦l, h⟧")
		carrier := a.Have(
			"the subspace's points are the interval",
			"⋃subtopology(real_topology, ⟦l, h⟧) = ⟦l, h⟧",
			Simp(Fwd(topological_space.SubtopologySpace), Fwd(RealSpace)),
			BySets())
		compactFactor := a.Have(
			"the closed interval is compact, so compact in its own subspace",
			"compact_in(subtopology(real_topology, ⟦l, h⟧), ⋃subtopology(real_topology, ⟦l, h⟧))",
			By(
				Normalized,
				carrier,
				compact.CompactInOwnSubtopology.At(realTopology, interval),
				ClosedIntervalCompact.At(l, h)))
		inclusion := a.Have(
			"the identity restricted to the subspace is continuous",
			"continuous_map(subtopology(real_topology, ⟦l, h⟧), real_topology, identity_map)",
			By(
				Where(continuous.FromSubtopology, "T", realTopology).
					Where("S", realTopology).
					Where("f", a.TermAs[Fun[Real, Real]]("identity_map⟨A:real⟩")).
					Where("s", interval),
				continuous.Identity.At(realTopology)))
		a.Show(
			"the three properties of the interval factor",
			By(carrier, compactFactor, inclusion))
	}),
})}

// CoordinateBoxCompact — the functions lying between two bounds l and h
// form a compact set of the power of the line: they are the product of the
// closed intervals ⟦l(a), h(a)⟧, each compact and included continuously.
var CoordinateBoxCompact = coordinateBoxCompactThm{family.Add(registry.ProofEntry{
	Name: "CoordinateBoxCompact",
	Key:  "prop_b593b1da7a4b595a",
	Build: family.Theorem("∀l h z:(A → real). "+
		"    compact_in(indexed_product_topology(𝕌, z, λa:A. real_topology), "+
		"        {f:A → real | ∀a:A. l(a) ≤ f(a) ∧ f(a) ≤ h(a)})", func(
		a *Argument,
		l, h, z *Arrow[A, Real],
	) {
		factors := a.Have(
			"each coordinate interval is a compact factor with continuous inclusion",
			"∀a:A. "+
				"    compact_in(subtopology(real_topology, ⟦l(a), h(a)⟧), "+
				"        ⋃subtopology(real_topology, ⟦l(a), h(a)⟧)) ∧ "+
				"    continuous_map(subtopology(real_topology, ⟦l(a), h(a)⟧), real_topology, identity_map)",
			Derive(func(b *Argument) {
				i := b.FixAs[A]("i")
				b.Show(
					"the interval between l(i) and h(i)",
					By(At(ClosedIntervalSubspace, l.Apply(i), h.Apply(i))))
			}))
		productCompact := a.Have(
			"so their product is compact",
			"compact_in(indexed_product_topology(𝕌, z, λa:A. real_topology), "+
				"    indexed_functions(𝕌⟨A:A⟩, z, λa:A. ⋃subtopology(real_topology, ⟦l(a), h(a)⟧)))",
			By(
				factors,
				RealSpace,
				product_topology.IndexedPowerCompactIncluded.At(z,
					a.TermAs[Set[Set[Real]]]("real_topology"),
					a.TermAs[Fun2[A, Set[Real], Bool]]("λa:A. subtopology(real_topology, ⟦l(a), h(a)⟧)"))))
		box := a.Have(
			"the product of the intervals is the set of functions between l and h",
			"indexed_functions(𝕌⟨A:A⟩, z, λa:A. ⋃subtopology(real_topology, ⟦l(a), h(a)⟧)) = "+
				"{f:(A → real) | ∀a:A. l(a) ≤ f(a) ∧ f(a) ≤ h(a)}",
			Simp(
				Fwd(topological_space.SubtopologySpace),
				Fwd(RealSpace),
				Fwd(indexed_functions.IndexedFunctionsDef),
				Fwd(RealClosedIntervalDef)),
			BySets())
		a.Show(
			"so the box is compact",
			By(box, productCompact))
	}),
})}

// IntervalBoxCompact — closed intervals ⟦l(i), h(i)⟧, one for each index i of
// I, form a compact set of the product of real lines over I: by Tychonoff the
// product of the intervals, each compact in its subspace topology, is compact,
// and the identity into the product of lines is continuous, each coordinate
// being a projection followed by the inclusion of an interval.
var IntervalBoxCompact = intervalBoxCompactThm{family.Add(registry.ProofEntry{
	Name: "IntervalBoxCompact",
	Key:  "prop_c4d8b1154e7e59b4",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). ∀z l h:(A → real).",
		Conclusion: "compact_in(indexed_product_topology(I, z, λi:A. real_topology), " +
			"    indexed_functions(I, z, λi:A. ⟦l(i), h(i)⟧))",
		Abbrev: Abbrev{
			{Name: "intervals", Text: "indexed_product_topology(I, " +
				"    z, " +
				"    λi:A. subtopology(real_topology, ⟦l(i), h(i)⟧))"},
		},
	}, func(a *Argument, I *Expr[Set[A]], z, l, h *Arrow[A, Real]) {
		factors := a.TermAs[Fun2[A, Set[Real], Bool]]("λi:A. subtopology(real_topology, ⟦l(i), h(i)⟧)")
		lines := a.TermAs[Fun2[A, Set[Real], Bool]]("λi:A. real_topology")
		intervals := a.TermAs[Set[Set[Fun[A, Real]]]]("«intervals»")
		points := a.TermAs[Set[Fun[A, Real]]](
			"indexed_functions(I, z, λi:A. ⋃subtopology(real_topology, ⟦l(i), h(i)⟧))")
		subspaces := a.Have(
			"each interval, in its subspace topology, has itself as its "+
				"points, is compact and includes continuously into the line",
			"∀i:A. "+
				"    ⋃subtopology(real_topology, ⟦l(i), h(i)⟧) = ⟦l(i), h(i)⟧ ∧ "+
				"    compact_in(subtopology(real_topology, ⟦l(i), h(i)⟧), "+
				"        ⋃subtopology(real_topology, ⟦l(i), h(i)⟧)) ∧ "+
				"    continuous_map(subtopology(real_topology, ⟦l(i), h(i)⟧), real_topology, identity_map)",
			By(ClosedIntervalSubspace))
		tychonoff := a.Have(
			"by Tychonoff the product of the intervals is compact in its own product topology",
			"compact_in(«intervals», indexed_functions(I, z, λi:A. ⋃subtopology(real_topology, ⟦l(i), h(i)⟧)))",
			By(
				subspaces,
				At(
					product_topology.Tychonoff.Inst(TypeBinder.BindA[Real](), TypeBinder.BindI[A]()),
					I,
					z,
					factors)))
		coordinates := a.Have(
			"each coordinate is continuous from the product of the intervals into the line",
			"∀i:A. i ∈ I ⇒ continuous_map(«intervals», real_topology, λf:(A → real). f(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[A]("i")
				index := b.Assume()
				projection := b.Have(
					"the projection to the interval at i is continuous",
					"continuous_map(«intervals», subtopology(real_topology, ⟦l(i), h(i)⟧), λf:(A → real). f(i))",
					By(
						index,
						At(
							product_topology.IndexedProjectionContinuous.Inst(TypeBinder.BindA[Real](), TypeBinder.BindI[A]()),
							I,
							z,
							factors,
							i)))
				b.Show(
					"followed by the inclusion of the interval into the line",
					By(
						subspaces.At(i),
						At(
							continuous.Compose.Read(projection),
							b.TermAs[Set[Set[Real]]]("real_topology"),
							b.TermAs[Fun[Real, Real]]("identity_map")),
						functions.ComposeIdentity.At(b.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(i)"))))
			}))
		inLines := a.Have(
			"a point of the product of the intervals is a point of the product of lines",
			"∀f:(A → real). f ∈ ⋃«intervals» ⇒ f ∈ indexed_functions(I, z, λi:A. ⋃real_topology)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, Real]]("f")
				point := b.Assume()
				b.Show(
					"off I it agrees with z, and every real is a point of the line",
					Simp(Fwd(RealSpace), Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(b.Simplified(
						point,
						Fwd(product_topology.IndexedProductCarrier),
						Fwd(indexed_functions.IndexedFunctionsDef))))
			}))
		inclusion := a.Have(
			"so the identity from the product of the intervals into the product of lines is continuous",
			"continuous_map(«intervals», "+
				"    indexed_product_topology(I, z, λi:A. real_topology), "+
				"    λf:(A → real). f)",
			By(
				inLines,
				coordinates,
				At(
					product_topology.IndexedProductTopology.Inst(TypeBinder.BindA[Real](), TypeBinder.BindI[A]()),
					I,
					z,
					factors),
				At(
					product_topology.IndexedContinuousIff.Inst(
						TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[A, Real]](), TypeBinder.BindI[A]()),
					I,
					z,
					lines,
					intervals,
					a.TermAs[Fun2[Fun[A, Real], A, Real]]("λf:(A → real). f"))))
		a.Show(
			"the image of the compact product of the intervals "+
				"under the inclusion is compact, and it is the box",
			By(
				tychonoff,
				subspaces,
				At(
					indexed_functions.IndexedFunctionsCongruence.Inst(TypeBinder.BindA[Real](), TypeBinder.BindI[A]()),
					I,
					z,
					a.TermAs[Fun2[A, Real, Bool]]("λi:A. ⋃subtopology(real_topology, ⟦l(i), h(i)⟧)"),
					a.TermAs[Fun2[A, Real, Bool]]("λi:A. ⟦l(i), h(i)⟧")),
				At(continuous.ImageCompact.Read(inclusion), points),
				set_image.ImageIdentity.At(points)))
	}),
})}

// PlaneTopologyWhole — the product topology on the plane is a topology whose space is the whole
// plane: a product of topologies is one, and its space ℝ × ℝ holds every pair of reals.
var PlaneTopologyWhole = planeTopologyWholeThm{family.Add(registry.ProofEntry{
	Name: "PlaneTopologyWhole",
	Key:  "prop_6aa3c4bafd606b42",
	Build: family.Theorem(Statement{
		Conclusion: "is_topology(product_topology(real_topology, real_topology)) ∧ " +
			"⋃product_topology(real_topology, real_topology) = 𝕌",
	}, func(a *Argument) {
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		a.Show(
			"the plane carries the product of two copies of the real line",
			SplitConj(
				Case(
					"a product of topologies is a topology",
					By(product_topology.ProductTopology.At(line, line), RealTopology),
				),
				Case(
					"every pair of reals lies in 𝕌 × 𝕌, the product of the spaces of its factors",
					BySets(
						set_product.InCrossProjections.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]()),
						product_topology.ProductSpace.At(line, line),
						RealSpace),
				),
			),
		)
	}),
})}
