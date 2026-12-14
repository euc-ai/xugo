// A family vanishes, read in any compatible chart, at the points off its support.
// Base support is local in charts and decreases under weighting, wedge and differentiation.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// SupportOutside — a family vanishes, in every compatible chart, at the
// coordinates of each point of the chart's domain off its support: the
// point lies in the carrier, and the support, the closure of the points at
// which some compatible chart reads a nonzero value, holds every such point.
var SupportOutside = supportOutsideThm{family.Add(registry.ProofEntry{
	Name: "SupportOutside",
	Key:  "prop_1db1cd1504fb6281",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀P:(num → num → real).",
		Hypotheses: []string{
			"compatible_chart(M, c)",
			"x ∈ fst(c)",
			"x ∉ manifold_form_support(M, ω)",
		},
		Conclusion: "ω(c, snd(c, x), P) = &0",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		x *Expr[A],
		P *Expr[Fun2[Nat, Nat, Real]],
		compatible, inDomain, offSupport Fact,
	) {
		domainOpen := a.Have(
			"the domain of c is an open set of M",
			"fst(c) ∈ M.topology",
			By(compatible, smooth_manifold.CompatibleChartDomainOpen.At(M, c)))
		inCarrier := a.Have(
			"so x lies in the carrier",
			"x ∈ ⋃M.topology",
			BySets(inDomain, domainOpen))
		offClosure := a.Simplified(offSupport, Fwd(SupportDef), Fwd(function_support.SupportDef))
		a.Show(
			"a point of the carrier off the closure is no point "+
				"at which some compatible chart reads a nonzero value",
			By(
				offClosure,
				compatible,
				inDomain,
				inCarrier,
				topological_space.SubsetClosure,
				set_basic.SubsetDef))
	}),
})}

var SupportClosed = supportClosedThm{family.Add(registry.ProofEntry{
	Name: "SupportClosed",
	Key:  "prop_f93921ff3aa0ac0f",
	Deps: []registry.EntryLike{SupportDef, function_support.SupportClosed},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"is_topology(M.topology)"},
		Conclusion: "closed_in(M.topology, manifold_form_support(M, ω))",
	},
		"The defining Boolean nonzero predicate is a function on the base type. SupportClosed "+
			"applies to its carrier-relative support, even for an arbitrary component family."),
})}

var SupportEmpty = supportEmptyThm{family.Add(registry.ProofEntry{
	Name: "SupportEmpty",
	Key:  "prop_eabf88b679a2eea7",
	Deps: []registry.EntryLike{
		SupportDef,
		FormOnDef,
		function_support.SupportEmpty,
		smooth_manifold.ChartDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)"},
		Conclusion: "manifold_form_support(M, ω) = ∅ ⇔ ω = «zero family»",
	},
		"An empty support makes every active chart value zero at every base point and "+
			"matrix. Chart surjectivity covers each coordinate image, and both normalization "+
			"clauses settle all other arguments. The zero family has empty nonzero locus."),
})}

var SupportCoordinate = supportCoordinateThm{family.Add(registry.ProofEntry{
	Name: "SupportCoordinate",
	Key:  "prop_ddba8838b4a0ea4a",
	Reading: "The left support uses the topology of the coordinate " +
		"image, not all of Euclidean space. A coordinate component need " +
		"not extend smoothly or without boundary support beyond that image.",
	Deps: []registry.EntryLike{
		SupportDef,
		FormOnDef,
		function_support.SupportRestrictOpen,
		function_support.SupportHomeomorphism,
		smooth_manifold.CompatibleTransition,
		vec_form.PullbackCompose,
		vec_form.PullbackIdentity,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)", "compatible_chart(M, c)"},
		Conclusion: "function_support(subtopology(euclidean_topology(M.dim), «chart image»(c)), " +
			"    λP:(num → num → real). &0, " +
			"    ω(c)) = " +
			"image(snd(c), fst(c) ∩ manifold_form_support(M, ω))",
	},
		"Transition pullbacks are invertible on open overlaps, so vanishing in one active chart is "+
			"equivalent to vanishing in every active chart. Thus the coordinate nonzero locus "+
			"corresponds to the base nonzero locus restricted to the chart domain. SupportRestrictOpen "+
			"and the chart homeomorphism carry the closures to the displayed equality."),
})}

var WeightSupport = weightSupportThm{family.Add(registry.ProofEntry{
	Name: "WeightSupport",
	Key:  "prop_ae911310e829a425",
	Deps: []registry.EntryLike{
		SupportDef,
		SupportClosed,
		WeightDef,
		function_support.SupportOutside,
		function_support.SupportClosed,
		function_support.SupportClosedBound,
		topological_space.InterClosed,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀f:(A → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_function(M, f)",
			"manifold_form_on(M, k, ω)",
		},
		Conclusion: "manifold_form_support(M, manifold_form_weight(M, f, ω)) ⊆ " +
			"function_support(M.topology, &0, f) ∩ manifold_form_support(M, ω)",
	},
		"Outside the intersection, either the scalar vanishes or all active "+
			"form values vanish. The weighted nonzero locus therefore lies in the "+
			"intersection of two closed supports, and closure preserves this bound."),
})}

var WedgeSupport = wedgeSupportThm{family.Add(registry.ProofEntry{
	Name:    "WedgeSupport",
	Key:     "prop_17183569639ab2e1",
	Reading: "No hypothesis: the bound holds for any two families, on any M.",
	Deps: []registry.EntryLike{
		SupportDef,
		function_support.SupportDef,
		WedgeDef,
		vec_form.WedgeDef,
		topological_space.ClosureMono,
	},
	Build: family.Card(
		"∀M:manifold_ops(A). "+
			"∀p q:num. "+
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
			"    manifold_form_support(M, manifold_form_wedge(M, p, q, α, β)) ⊆ "+
			"    manifold_form_support(M, α) ∩ manifold_form_support(M, β)",
		"In an active chart every wedge coefficient at a point is a sum of products of a "+
			"value of α and a value of β there, so it vanishes where all values of either factor "+
			"vanish. The nonzero locus of the wedge lies in the meet of the two nonzero loci, "+
			"and closure is monotone: the closure of a meet lies in the meet of the closures."),
})}

var ExteriorDerivativeSupport = exteriorDerivativeSupportThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeSupport",
	Key:  "prop_b86925580c68721f",
	Deps: []registry.EntryLike{
		SupportDef,
		SupportClosed,
		FormOnDef,
		ExteriorDerivativeDef,
		function_support.SupportClosedBound,
		vec_smooth.PartialDerivativeLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)"},
		Conclusion: "manifold_form_support(M, manifold_exterior_derivative(M, k, ω)) ⊆ " +
			"manifold_form_support(M, ω)",
	},
		"On the open complement of the base support, every coordinate coefficient is identically "+
			"zero locally. PartialDerivativeLocal makes all exterior derivative coefficients zero "+
			"there. The original support is closed, so it bounds the derivative support."),
})}

var SupportRestrict = supportRestrictThm{family.Add(registry.ProofEntry{
	Name: "SupportRestrict",
	Key:  "prop_46150da6602233c3",
	Deps: []registry.EntryLike{
		SupportDef,
		RestrictDef,
		SupportCoordinate,
		smooth_manifold.ChartRestrict,
		smooth_manifold.OpenCompatibleChart,
		function_support.SupportRestrictOpen,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)", "U ∈ M.topology"},
		Conclusion: "manifold_form_support(open_submanifold(M, U), manifold_form_restrict(M, U, ω)) = " +
			"U ∩ manifold_form_support(M, ω)",
	},
		"At a point of U, restrict any active ambient chart to U; it remains compatible and "+
			"has the same coordinate map. The restricted family therefore has exactly the ambient "+
			"nonzero locus intersected with U. SupportRestrictOpen identifies their closures."),
})}
