// comparison_sets.go — closed sets cut out by comparing real functions:
// where one continuous real function is at most another, where two agree,
// and, on the power of the line, the sets cut out by inequalities between
// affine functions of single coordinates.

package real_valued

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ClosedWhereLessEq — where one continuous real function is at most
// another is a closed set: it is the preimage of the closed ray of the
// reals at most zero under f - g.
var ClosedWhereLessEq = closedWhereLessEqThm{family.Add(registry.ProofEntry{
	Name: "ClosedWhereLessEq",
	Key:  "prop_dc3c89fbd738cd55",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f g:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"continuous_map(T, real_topology, f)",
			"continuous_map(T, real_topology, g)",
		},
		Conclusion: "closed_in(T, {x:A | x ∈ ⋃T ∧ f(x) ≤ g(x)})",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		f, g *Arrow[A, Real],
		topology, continuousF, continuousG Fact,
	) {
		difference := a.TermAs[Fun[A, Real]]("λx:A. f(x) - g(x)")
		differenceContinuous := a.Have(
			"f - g is continuous",
			"continuous_map(T, real_topology, λx:A. f(x) - g(x))",
			By(topology, continuousF, continuousG, ContinuousRealSub.At(T, f, g)))
		preimage := a.Have(
			"the set is the preimage of the ray under f - g",
			"preimage_on(⋃T, λx:A. f(x) - g(x), {x:real | x ≤ &0}) = {x:A | x ∈ ⋃T ∧ f(x) ≤ g(x)}",
			Derive(func(b *Argument) {
				sign := b.Have(
					"f(x) - g(x) ≤ 0 exactly when f(x) ≤ g(x)",
					"∀x:A. f(x) - g(x) ≤ &0 ⇔ f(x) ≤ g(x)",
					Derive(func(c *Argument) {
						c.FixAs[A]("x")
						c.Show(
							"subtract g(x)",
							ByArith())
					}))
				b.Show(
					"compare memberships pointwise",
					BySets(sign))
			}))
		a.Show(
			"the preimage of a closed set under a continuous map is closed",
			By(
				preimage,
				differenceContinuous,
				continuous.ClosedPreimage.At(T, a.TermAs[Set[Set[Real]]]("real_topology"), difference),
				real_topology.NonpositiveClosed))
	}),
})}

// ClosedWhereEq — where two continuous real functions agree is a closed set:
// it is where each is at most the other, an intersection of two closed sets.
var ClosedWhereEq = closedWhereEqThm{family.Add(registry.ProofEntry{
	Name: "ClosedWhereEq",
	Key:  "prop_e136b30db9965527",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f g:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"continuous_map(T, real_topology, f)",
			"continuous_map(T, real_topology, g)",
		},
		Conclusion: "closed_in(T, {x:A | x ∈ ⋃T ∧ f(x) = g(x)})",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		f, g *Arrow[A, Real],
		topology, continuousF, continuousG Fact,
	) {
		both := a.Have(
			"f = g is where f ≤ g and g ≤ f",
			"{x:A | x ∈ ⋃T ∧ f(x) = g(x)} = {x:A | x ∈ ⋃T ∧ f(x) ≤ g(x)} ∩ {x:A | x ∈ ⋃T ∧ g(x) ≤ f(x)}",
			BySets(real_construction.LessEqAntisym))
		a.Show(
			"each comparison is closed, and so is their intersection",
			By(
				both,
				topology,
				continuousF,
				continuousG,
				ClosedWhereLessEq.At(T, f, g),
				ClosedWhereLessEq.At(T, g, f),
				topological_space.InterClosed.At(
					T,
					a.TermAs[Set[A]]("{x:A | x ∈ ⋃T ∧ f(x) ≤ g(x)}"),
					a.TermAs[Set[A]]("{x:A | x ∈ ⋃T ∧ g(x) ≤ f(x)}"))))
	}),
})}

// ContinuousAffineCoordinate — an affine function b·f(i) + c of one
// coordinate is continuous on the power of the line.
var ContinuousAffineCoordinate = continuousAffineCoordinateThm{family.Add(registry.ProofEntry{
	Name: "ContinuousAffineCoordinate",
	Key:  "prop_16c617a4814653",
	Build: family.Theorem(Statement{
		Binders:    "∀z:(A → real). ∀i:A. ∀b c:real.",
		Conclusion: "continuous_map(«productSpace»(z), real_topology, λf:(A → real). b * f(i) + c)",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
		},
	}, func(
		a *Argument,
		z *Arrow[A, Real],
		i *Expr[A],
		b, c *Expr[Real],
	) {
		everyIndex := a.TermAs[Set[A]]("𝕌")
		realLines := a.TermAs[Fun2[A, Set[Real], Bool]]("λa:A. real_topology")
		product := a.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(z)")
		coordinate := a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(i)")
		scaled := a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). b * f(i)")
		projection := a.Have(
			"the i-th coordinate is continuous",
			"continuous_map(«productSpace»(z), real_topology, λf:(A → real). f(i))",
			By(
				product_topology.IndexedProjectionContinuous.At(everyIndex, z, realLines, i),
				set_basic.InUniv.At(i)))
		scaledContinuous := a.Have(
			"so is b times it",
			"continuous_map(«productSpace»(z), real_topology, λf:(A → real). b * f(i))",
			By(
				projection,
				product_topology.IndexedProductTopology.At(everyIndex, z, realLines),
				ContinuousRealConstant.At(product, b),
				ContinuousRealMul.At(product, a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). b"), coordinate)))
		a.Show(
			"and adding the constant c keeps it continuous",
			By(
				scaledContinuous,
				product_topology.IndexedProductTopology.At(everyIndex, z, realLines),
				ContinuousRealConstant.At(product, c),
				ContinuousRealAdd.At(product, scaled, a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). c"))))
	}),
})}

// ClosedAffineHalfspaces — the functions satisfying the coordinate
// inequalities b·f(l(a)) ≤ c·f(r(a)) + d(a) for every a ∈ U form a closed
// set of the power of the line: each inequality compares two continuous
// affine functions of one coordinate, and the set is the intersection over
// U of these closed sets.
var ClosedAffineHalfspaces = closedAffineHalfspacesThm{family.Add(registry.ProofEntry{
	Name: "ClosedAffineHalfspaces",
	Key:  "prop_d9f389922793a92d",
	Build: family.Theorem(Statement{
		Binders: "∀z d:(A → real). ∀l r:(A → A). ∀U:set(A). ∀b c:real.",
		Conclusion: "closed_in(«productSpace»(z), " +
			"    {f:A → real | ∀a:A. a ∈ U ⇒ b * f(l(a)) ≤ c * f(r(a)) + d(a)})",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
		},
	}, func(
		a *Argument,
		z, d *Arrow[A, Real],
		l, r *Arrow[A, A],
		U *Expr[Set[A]],
		b, c *Expr[Real],
	) {
		everyIndex := a.TermAs[Set[A]]("𝕌")
		realTopology := a.TermAs[Set[Set[Real]]]("real_topology")
		realLines := a.TermAs[Fun2[A, Set[Real], Bool]]("λa:A. real_topology")
		product := a.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(z)")
		topology := a.Have(
			"the power of the line is a topology",
			"is_topology(«productSpace»(z))",
			By(product_topology.IndexedProductTopology.At(everyIndex, z, realLines)))
		whole := a.Have(
			"every function is a point of it",
			"⋃«productSpace»(z) = 𝕌",
			By(real_topology.RealSpace, product_topology.IndexedPowerWhole.At(z, realTopology)))
		oneInequality := a.Have(
			"one inequality cuts out a closed set",
			"∀a:A. closed_in(«productSpace»(z), {f:(A → real) | b * f(l(a)) ≤ c * f(r(a)) + d(a)})",
			Derive(func(e *Argument) {
				i := e.FixAs[A]("i")
				asOrdering := e.Have(
					"it is where one affine coordinate function is at most another",
					"{f:(A → real) | f ∈ ⋃«productSpace»(z) ∧ b * f(l(i)) + &0 ≤ c * f(r(i)) + d(i)} = "+
						"{f:(A → real) | b * f(l(i)) ≤ c * f(r(i)) + d(i)}",
					Derive(func(g *Argument) {
						zeroShift := g.Have(
							"adding zero changes nothing",
							"∀f:(A → real). b * f(l(i)) + &0 ≤ c * f(r(i)) + d(i) ⇔ b * f(l(i)) ≤ c * f(r(i)) + d(i)",
							Derive(func(h *Argument) {
								h.FixAs[Fun[A, Real]]("f")
								h.Show(
									"drop the zero",
									ByArith())
							}))
						g.Show(
							"and every function is a point of the power",
							BySets(zeroShift, whole))
					}))
				e.Show(
					"the two sides are continuous",
					By(
						asOrdering,
						topology,
						At(ContinuousAffineCoordinate, z, l.Apply(i), b, e.TermAs[Real]("&0")),
						At(ContinuousAffineCoordinate, z, r.Apply(i), c, d.Apply(i)),
						At(
							ClosedWhereLessEq,
							product,
							e.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). b * f(l(i)) + &0"),
							e.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). c * f(r(i)) + d(i)"))))
			}))
		a.Show(
			"an intersection of closed sets of the power is closed",
			By(
				oneInequality,
				topology,
				whole,
				topological_space.IndexedIntersClosedWhole.At(product,
					U,
					a.TermAs[Fun2[A, Fun[A, Real], Bool]]("λa:A. {f:(A → real) | b * f(l(a)) ≤ c * f(r(a)) + d(a)}"))))
	}),
})}
