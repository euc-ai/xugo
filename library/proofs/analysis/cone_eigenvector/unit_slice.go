package cone_eigenvector

// The compactness of the unit slice: the functions of the cone normalized
// to the value 1 at the unit form a compact set in the topology of
// pointwise convergence.

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitSliceCompact — the functions of a closed cone of nonnegative
// functions bounded coordinatewise by k(a)·f(u), normalized to f(u) = 1,
// form a compact set in the topology of pointwise convergence: they are
// the part of the closed cone inside the box between the indicator of u
// and the bounds k pinned to 1 at u, and that box is a product of compact
// intervals.
var UnitSliceCompact = unitSliceCompactThm{family.Add(registry.ProofEntry{
	Name: "UnitSliceCompact",
	Key:  "prop_ae6de0772e76e083",
	Build: family.Theorem(Statement{
		Binders: "∀z k:(A → real). ∀u:A. ∀C:set(A → real).",
		Hypotheses: []string{
			"closed_in(«productSpace»(z), C)",
			"∀f:(A → real). ∀a:A. f ∈ C ⇒ &0 ≤ f(a) ∧ f(a) ≤ k(a) * f(u)",
		},
		Conclusion: "compact_in(«productSpace»(z), «unitSlice»(C, u))",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
			{Name: "unitSlice", Text: "λD:set(A → real). λv:A. {q:(A → real) | q ∈ D ∧ q(v) = &1}"},
		},
	}, func(
		a *Argument,
		z, k *Arrow[A, Real],
		u *Expr[A],
		C *Expr[Set[Fun[A, Real]]],
		closedC, bounded Fact,
	) {
		boxSet := a.TermAs[Set[Fun[A, Real]]](
			"{f:(A → real) | ∀a:A. COND(a = u, &1, &0) ≤ f(a) ∧ f(a) ≤ COND(a = u, &1, k(a))}")
		boxCompact := a.Have(
			"the functions between the indicator of u and the bounds k pinned to 1 at u form a compact box",
			"compact_in(«productSpace»(z), "+
				"    {f:(A → real) | ∀a:A. COND(a = u, &1, &0) ≤ f(a) ∧ f(a) ≤ COND(a = u, &1, k(a))})",
			By(At(
				real_topology.CoordinateBoxCompact,
				a.TermAs[Fun[A, Real]]("λa:A. COND(a = u, &1, &0)"),
				a.TermAs[Fun[A, Real]]("λa:A. COND(a = u, &1, k(a))"),
				z)))
		sliceInBox := a.Have(
			"the unit slice is the part of the cone inside the box",
			"{f:(A → real) | ∀a:A. COND(a = u, &1, &0) ≤ f(a) ∧ f(a) ≤ COND(a = u, &1, k(a))} ∩ C = "+
				"«unitSlice»(C, u)",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				sameMembers := b.Have(
					"a cone function lies in the box exactly when its value at u is 1",
					"(f ∈ C ∧ (∀a:A. COND(a = u, &1, &0) ≤ f(a) ∧ f(a) ≤ COND(a = u, &1, k(a)))) ⇔ (f ∈ C ∧ f(u) = &1)",
					SplitIff(
						Forward(
							"the box pins the value at u to 1",
							Given(func(c *Argument, inBox Fact) {
								parts := c.Conjuncts(
									inBox,
									"f is in the cone",
									"f lies in the box")
								c.Show(
									"read the box at u",
									ByArith(parts[1].At(u), parts[0]))
							}),
						),
						Backward(
							"a cone function with value 1 at u lies in the box",
							Given(func(c *Argument, unit Fact) {
								c.Show(
									"f is in the cone and between the bounds",
									SplitConj(
										Case(
											"f is in the cone",
											By(unit)),
										Case(
											"f lies between the bounds at each coordinate",
											Derive(func(d *Argument) {
												i := d.FixAs[A]("i")
												d.Cases(d.TermAs[Bool]("i = u"))
												d.When(
													"at u both bounds are 1",
													func(e *Argument, atU Fact) {
														e.Show(
															"and f(u) = 1",
															ByArith(atU, unit))
													})
												d.Otherwise(
													"elsewhere the cone's coordinate bound applies",
													func(e *Argument, notU Fact) {
														bounds := e.Have(
															"the coordinate bound at i",
															"&0 ≤ f(i) ∧ f(i) ≤ k(i) * f(u)",
															By(bounded.At(f, i), unit))
														e.Show(
															"with f(u) = 1",
															ByArith(notU, bounds, unit))
													})
											})),
									))
							}),
						),
					))
				b.Show(
					"so the two sets have the same members",
					BySets(sameMembers))
			}))
		a.Show(
			"a closed part of a compact set is compact",
			By(
				sliceInBox,
				closedC,
				boxCompact,
				compact.CompactInterClosed.At(
					a.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(z)"),
					boxSet,
					C)))
	}),
})}
