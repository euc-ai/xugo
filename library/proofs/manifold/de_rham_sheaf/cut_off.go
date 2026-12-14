// cut_off.go — the sheaves of forms are fine: a form on W ∩ V weighted by a
// smooth function supported in V and extended by zero is a form on W, the
// cut-off is linear and commutes with restriction, and over a locally finite
// partition of unity subordinate to a covering family the cut-offs are
// partition operators, so each sheaf of forms is acyclic.

package de_rham_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/registry"
)

// CutOffAtChart — at a compatible chart c whose domain lies in W, the cut-off
// of a family ω reads ψ at the point of each coordinate in the image of the part
// of the domain in V, times ω at c cut down to V, and zero elsewhere: the
// domain of c meets W ∩ V where it meets V, and c cut down to V is a compatible
// chart of the open submanifold W ∩ V.
var CutOffAtChart = cutOffAtChartThm{family.Add(registry.ProofEntry{
	Name: "CutOffAtChart",
	Key:  "prop_67d3870542728d03",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀W V:set(A). " +
			"∀ψ:(A → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"W ∈ M.topology", "V ∈ M.topology", "compatible_chart(M, c)", "fst(c) ⊆ W"},
		Conclusion: "«cutOff»(V, W, ω, c) = " +
			"(λy:(num → real). λP:(num → num → real). " +
			"    COND(y ∈ image(snd(c), fst(c) ∩ V), " +
			"        ψ(inverse_on(fst(c), snd(c), y)) * ω((fst(c) ∩ V, snd(c)), y, P), " +
			"        &0))",
	}, func(
		a *Argument,
		manifold Fact,
		W, V *Expr[Set[A]],
		ψ *Arrow[A, Real],
		ω *Expr[manifoldForm],
		c *Expr[chart],
		wOpen, vOpen, compatible, inside Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		n := a.TermAs[Nat]("M.dim")
		domain := a.TermAs[Set[A]]("fst(c)")
		coordinate := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
		cutDomain := a.TermAs[Set[A]]("fst(c) ∩ V")
		cut := a.TermAs[chart]("(fst(c) ∩ V, snd(c))")
		atlas := smooth_manifold.SmoothManifoldAtlas.Read(manifold)
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		inW := a.Have(
			"c is a compatible chart of the open submanifold W",
			"compatible_chart(open_submanifold(M, W), c)",
			By(atlas, wOpen, compatible, inside, smooth_manifold.OpenCompatibleChart.At(M, W, c)))
		trace := a.Have(
			"the domain of c, inside W, meets W ∩ V where it meets V",
			"fst(c) ∩ (W ∩ V) = fst(c) ∩ V",
			BySets(inside))
		both := a.Have(
			"W ∩ V is open",
			"W ∩ V ∈ M.topology",
			By(topology, wOpen, vOpen, topological_space.InterOpen.At(T, W, V)))
		injective := a.Have(
			"c is one-to-one on its domain",
			"injective_on(fst(c), snd(c))",
			By(
				compatible,
				smooth_manifold.CompatibleChartIsChart.At(M, c),
				smooth_manifold.ChartInjective.At(n, T, c)))
		cutOpen := a.Have(
			"the domain of c meets V in an open set",
			"fst(c) ∩ V ∈ M.topology",
			By(
				compatible,
				vOpen,
				topology,
				smooth_manifold.CompatibleChartIsChart.At(M, c),
				smooth_manifold.ChartDomainOpen.At(n, T, c),
				topological_space.InterOpen.At(T, domain, V)))
		cutInside := a.Have(
			"c cut down to V has its domain in W ∩ V and in the domain of c",
			"fst((fst(c) ∩ V, snd(c))) ⊆ W ∩ V ∧ fst(c) ∩ V ⊆ fst(c)",
			BySets(inside, pairs.Fst.At(cutDomain, coordinate)))
		cutCompatible := a.Have(
			"c cut down to V is a compatible chart of the open submanifold W ∩ V",
			"compatible_chart(open_submanifold(M, W ∩ V), (fst(c) ∩ V, snd(c)))",
			By(
				atlas,
				compatible,
				cutOpen,
				cutInside,
				both,
				smooth_manifold.CompatibleChartRestrict.At(M, c, cutDomain),
				smooth_manifold.OpenCompatibleChart.At(M, a.TermAs[Set[A]]("W ∩ V"), cut)))
		points := a.Have(
			"a coordinate in the cut image is that of a point of W ∩ V, the same through c and its cut",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ image(snd(c), fst(c) ∩ V)"},
				Conclusion: "inverse_on(fst(c) ∩ V, snd(c), y) = inverse_on(fst(c), snd(c), y) ∧ " +
					"inverse_on(fst(c), snd(c), y) ∈ W ∩ V",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[point]("y")
				inCut := b.Assume()
				b.Show(
					"the cut domain lies in the domain of c, and in W ∩ V",
					BySets(
						inside,
						injective,
						cutInside,
						inCut,
						functions.InverseOnSubset.At(domain, cutDomain, coordinate, y),
						smooth_manifold.ChartPointIn.At(c, cutDomain, y)))
			}))
		a.Do(Funext())
		y := a.FixAs[point]("y")
		a.FixAs[Fun2[Nat, Nat, Real]]("P")
		a.Show(
			"the extension reads the weighted form at c cut to W ∩ V, which is c cut to V",
			Simp(Fwd(differential_form.ExtendZeroDef), Fwd(differential_form.WeightDef)),
			By(
				points.At(y),
				cutCompatible,
				inW,
				trace,
				both,
				pairs.Fst.At(cutDomain, coordinate),
				pairs.Snd.At(cutDomain, coordinate),
				functions.NormalizeOnIn.At(
					a.TermAs[Set[A]]("W ∩ V"),
					a.TermAs[Real]("&0"),
					ψ,
					a.TermAs[A]("inverse_on(fst(c), snd(c), y)"))))
	}),
})}

// CutOffForm — the cut-off of a form on W ∩ V is a form on W, for ψ smooth on
// an open U containing W with its support in V. The weight ψ, cut to W ∩ V, is
// smooth there (smooth_manifold.FunctionRestrict), so the weighted form is a
// form on W ∩ V (differential_form.WeightForm). Its support lies in the trace on
// W of the support of ψ, a set closed in W inside W ∩ V; closed in W ∩ V, it is
// then closed in W, and the extension by zero is a form
// (differential_form.ExtendZeroForm).
var CutOffForm = cutOffFormThm{family.Add(registry.ProofEntry{
	Name: "CutOffForm",
	Key:  "prop_a039459aad8c5b87",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀U W V:set(A). " +
			"∀ψ:(A → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"W ∈ M.topology",
			"V ∈ M.topology",
			"W ⊆ U",
			"smooth_manifold_function(open_submanifold(M, U), ψ)",
			"function_support(open_submanifold(M, U).topology, &0, ψ) ⊆ V",
			"manifold_form_on(open_submanifold(M, W ∩ V), k, ω)",
		},
		Conclusion: "manifold_form_on(open_submanifold(M, W), k, «cutOff»(V, W, ω))",
		Abbrev: Abbrev{
			{Name: "weighted", Text: "manifold_form_weight(open_submanifold(M, W ∩ V), " +
				"    normalize_on(W ∩ V, &0, ψ), " +
				"    ω)"},
			{Name: "trace", Text: "function_support(open_submanifold(M, U).topology, &0, ψ) ∩ W"},
			{Name: "nonzero", Text: "{x:A | " +
				"    x ∈ ⋃open_submanifold(M, W ∩ V).topology ∧ " +
				"    (∃c:prod(set(A), A → num → real). " +
				"        compatible_chart(open_submanifold(M, W ∩ V), c) ∧ " +
				"        x ∈ fst(c) ∧ " +
				"        (∃P:(num → num → real). «weighted»(c, snd(c, x), P) ≠ &0))}"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		k *Expr[Nat],
		U, W, V *Expr[Set[A]],
		ψ *Arrow[A, Real],
		ω *Expr[manifoldForm],
		uOpen, wOpen, vOpen, inU, smooth, supported, form Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		WV := a.TermAs[Set[A]]("W ∩ V")
		subU := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
		subW := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W)")
		subWV := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W ∩ V)")
		topU := a.TermAs[Set[Set[A]]]("open_submanifold(M, U).topology")
		topWV := a.TermAs[Set[Set[A]]]("open_submanifold(M, W ∩ V).topology")
		weightU := a.TermAs[Fun[A, Real]]("normalize_on(W ∩ V, &0, ψ)")
		weighted := a.TermAs[manifoldForm]("«weighted»")
		trace := a.TermAs[Set[A]]("«trace»")
		nonzero := a.TermAs[Set[A]]("«nonzero»")
		support := a.TermAs[Set[A]]("manifold_form_support(open_submanifold(M, W ∩ V), «weighted»)")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		inside := a.Have(
			"W ∩ V lies in U and in W",
			"W ∩ V ⊆ U ∧ W ∩ V ⊆ W",
			BySets(inU))
		open := a.Have(
			"W ∩ V is open in M, in the open submanifold U and in the open submanifold W",
			"W ∩ V ∈ M.topology ∧ "+
				"W ∩ V ∈ open_submanifold(M, U).topology ∧ "+
				"W ∩ V ∈ open_submanifold(M, W).topology",
			BySets(
				uOpen,
				vOpen,
				wOpen,
				inU,
				topology,
				topological_space.InterOpen.At(T, W, V),
				topological_space.OpenInOpenSubtopology.At(T, U, WV),
				topological_space.OpenInOpenSubtopology.At(T, W, WV)))
		weightedForm := a.Have(
			"ψ cut to W ∩ V is smooth there, so the weighted form is a form on W ∩ V",
			"manifold_form_on(open_submanifold(M, W ∩ V), k, «weighted»)",
			By(
				manifold,
				uOpen,
				smooth,
				inside,
				open,
				form,
				smooth_manifold.FunctionRestrict.At(subU, WV, ψ),
				smooth_manifold.NestedOpenSubmanifold.At(M, WV, U),
				differential_form.WeightForm.At(subWV, k, weightU, ω)))
		spaceU := a.Have(
			"the points where ψ is not zero lie in the open submanifold U",
			"{x:A | x ∈ ⋃open_submanifold(M, U).topology ∧ ψ(x) ≠ &0} ⊆ ⋃open_submanifold(M, U).topology",
			BySets())
		supportClosedU := a.Have(
			"the support of ψ is closed in the open submanifold U",
			"closed_in(open_submanifold(M, U).topology, "+
				"    function_support(open_submanifold(M, U).topology, &0, ψ))",
			By(
				manifold,
				uOpen,
				spaceU,
				smooth_manifold.OpenSubmanifold.At(M, U),
				smooth_manifold.SmoothManifoldTopology.At(subU),
				function_support.SupportDef.At(topU, a.TermAs[Real]("&0"), ψ),
				topological_space.ClosureClosed.At(
					topU,
					a.TermAs[Set[A]]("{x:A | x ∈ ⋃open_submanifold(M, U).topology ∧ ψ(x) ≠ &0}"))))
		uMeetsW := a.Have(
			"U meets W in W",
			"U ∩ W = W",
			BySets(inU))
		traceClosedW := a.Have(
			"its trace on W is closed in W",
			"closed_in(subtopology(M.topology, W), «trace»)",
			By(
				uMeetsW,
				supportClosedU,
				smooth_manifold.OpenSubmanifoldDef.At(M, U),
				topological_space.SubtopologySubtopology.At(T, U, W),
				topological_space.ClosedInSubtopology.At(topU, W, trace)))
		traceInside := a.Have(
			"the trace lies in W ∩ V, the support of ψ lying in V",
			"W ∩ (W ∩ V) = W ∩ V ∧ «trace» = «trace» ∩ (W ∩ V) ∧ «trace» ⊆ W ∩ V",
			BySets(supported))
		traceClosedWV := a.Have(
			"so the trace is closed in W ∩ V",
			"subtopology(subtopology(M.topology, W), W ∩ V) = subtopology(M.topology, W ∩ V) ∧ "+
				"closed_in(subtopology(M.topology, W ∩ V), «trace»)",
			By(
				traceClosedW,
				traceInside,
				topological_space.SubtopologySubtopology.At(T, W, WV),
				topological_space.ClosedInSubtopology.At(
					a.TermAs[Set[Set[A]]]("subtopology(M.topology, W)"), WV, trace)))
		weightInTrace := a.Have(
			"a point of W ∩ V where ψ is not zero lies in the trace",
			"∀x:A. x ∈ W ∩ V ∧ ψ(x) ≠ &0 ⇒ x ∈ «trace»",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				given := b.Assume()
				inSpace := b.Have(
					"x is a point of the open submanifold U, in W",
					"x ∈ ⋃open_submanifold(M, U).topology ∧ x ∈ W",
					BySets(uOpen, inU, given, topological_space.SubtopologySpaceOfOpen.At(T, U)))
				b.Show(
					"where ψ is not zero, so x lies in the support of ψ",
					BySets(
						inSpace,
						given,
						function_support.SupportDef.At(topU, b.TermAs[Real]("&0"), ψ),
						topological_space.SubsetClosure.At(
							topU,
							b.TermAs[Set[A]]("{x:A | x ∈ ⋃open_submanifold(M, U).topology ∧ ψ(x) ≠ &0}"))))
			}))
		weightNonzero := a.Have(
			"where the weighted form is not zero at a chart "+
				"point, the point lies in W ∩ V and ψ is not zero there",
			Statement{
				Binders: "∀x:A. ∀c:prod(set(A), A → num → real). ∀P:(num → num → real).",
				Hypotheses: []string{
					"compatible_chart(open_submanifold(M, W ∩ V), c)",
					"x ∈ fst(c)",
					"«weighted»(c, snd(c, x), P) ≠ &0",
				},
				Conclusion: "x ∈ W ∩ V ∧ ψ(x) ≠ &0",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				c := b.FixAs[chart]("c")
				P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
				given := b.Assume()
				injective := b.Have(
					"c is one-to-one on its domain",
					"injective_on(fst(c), snd(c))",
					By(
						given,
						smooth_manifold.CompatibleChartIsChart.At(subWV, c),
						smooth_manifold.ChartInjective.At(
							b.TermAs[Nat]("open_submanifold(M, W ∩ V).dim"),
							topWV,
							c)))
				b.Show(
					"the weight at the point of the coordinate is ψ cut to W ∩ V at x, not zero",
					By(
						given,
						injective,
						differential_form.WeightDef.At(subWV, weightU, ω, c, b.TermAs[point]("snd(c, x)"), P),
						functions.InverseOnLeft.At(
							b.TermAs[Set[A]]("fst(c)"),
							b.TermAs[Fun2[A, Nat, Real]]("snd(c)"),
							x),
						functions.NormalizeOnDef.At(WV, b.TermAs[Real]("&0"), ψ),
						real_ring.MulLeftZero))
			}))
		supportReading := a.Have(
			"the support of the weighted form is the closure in W ∩ V of the points where it is not zero",
			"manifold_form_support(open_submanifold(M, W ∩ V), «weighted») = "+
				"closure(open_submanifold(M, W ∩ V).topology, «nonzero»)",
			Simp(Fwd(differential_form.SupportDef), Fwd(function_support.SupportDef)),
			By(smooth_manifold.OpenSubmanifoldDef.At(M, WV)))
		nonzeroInTrace := a.Have(
			"those points lie in the trace, and in W ∩ V",
			"«nonzero» ⊆ «trace» ∧ «nonzero» ⊆ ⋃open_submanifold(M, W ∩ V).topology",
			BySets(weightNonzero, weightInTrace))
		supportInTrace := a.Have(
			"so the support of the weighted form lies in the trace",
			"manifold_form_support(open_submanifold(M, W ∩ V), «weighted») ⊆ «trace»",
			By(
				supportReading,
				nonzeroInTrace,
				traceClosedWV,
				smooth_manifold.OpenSubmanifoldDef.At(M, WV),
				topological_space.ClosureMinimal.At(topWV, nonzero, trace)))
		supportClosedWV := a.Have(
			"and, a closure, it is closed in W ∩ V",
			"closed_in(subtopology(M.topology, W ∩ V), "+
				"    manifold_form_support(open_submanifold(M, W ∩ V), «weighted»))",
			By(
				manifold,
				supportReading,
				nonzeroInTrace,
				open,
				smooth_manifold.OpenSubmanifold.At(M, WV),
				smooth_manifold.SmoothManifoldTopology.At(subWV),
				smooth_manifold.OpenSubmanifoldDef.At(M, WV),
				topological_space.ClosureClosed.At(topWV, nonzero)))
		supportClosedW := a.Have(
			"inside the trace, closed in W, it is closed in W",
			"closed_in(subtopology(M.topology, W), "+
				"    manifold_form_support(open_submanifold(M, W ∩ V), «weighted»))",
			By(
				traceClosedW,
				supportClosedWV,
				supportInTrace,
				traceClosedWV,
				traceInside,
				topological_space.SubtopologyTopology.Read(topology).At(W),
				topological_space.ClosedInSubtopologyInsideClosed.At(
					a.TermAs[Set[Set[A]]]("subtopology(M.topology, W)"),
					WV,
					support,
					trace)))
		a.Show(
			"the weighted form, its support closed in W, extends by zero to a form on W",
			By(
				manifold,
				supportClosedW,
				wOpen,
				inside,
				open,
				weightedForm,
				smooth_manifold.OpenSubmanifold.At(M, W),
				smooth_manifold.OpenSubmanifoldDef.At(M, W),
				smooth_manifold.NestedOpenSubmanifold.At(M, WV, W),
				differential_form.ExtendZeroForm.At(subW, k, WV, weighted)))
	}),
})}

// CutOffLinear — the cut-off is linear: weighting and extending by zero are
// taken chart by chart and point by point, where they are multiplication by a
// number or a choice between the value and zero.
var CutOffLinear = cutOffLinearThm{family.Add(registry.ProofEntry{
	Name: "CutOffLinear",
	Key:  "prop_441c76b02584c8f2",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀W V:set(A). ∀ψ:(A → real).",
		Conclusion: "(∀ω η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    «cutOff»(V, " +
			"        W, " +
			"        λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"            ω(c, y, P) + η(c, y, P)) = " +
			"    (λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"        «cutOff»(V, W, ω, c, y, P) + «cutOff»(V, W, η, c, y, P))) ∧ " +
			"(∀r:real. ∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    «cutOff»(V, " +
			"        W, " +
			"        λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"            r * ω(c, y, P)) = " +
			"    (λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"        r * «cutOff»(V, W, ω, c, y, P)))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		W, V *Expr[Set[A]],
		ψ *Arrow[A, Real],
	) {
		a.Show(
			"at each chart and coordinate the cut-off is either the weight times the value or zero",
			SplitConj(
				Case(
					"so it carries a sum to the sum",
					Derive(func(b *Argument) {
						b.FixAs[manifoldForm]("ω")
						b.FixAs[manifoldForm]("η")
						b.Do(Funext())
						b.FixAs[chart]("c")
						b.FixAs[point]("y")
						b.FixAs[Fun2[Nat, Nat, Real]]("P")
						b.Show(
							"the weight distributes over the sum, and zero plus zero is zero",
							Simp(Fwd(differential_form.ExtendZeroDef), Fwd(differential_form.WeightDef)),
							ByArith())
					})),
				Case(
					"and a multiple to the multiple",
					Derive(func(b *Argument) {
						b.FixAs[Real]("r")
						b.FixAs[manifoldForm]("ω")
						b.Do(Funext())
						b.FixAs[chart]("c")
						b.FixAs[point]("y")
						b.FixAs[Fun2[Nat, Nat, Real]]("P")
						b.Show(
							"the weight commutes with the multiple, and a multiple of zero is zero",
							Simp(Fwd(differential_form.ExtendZeroDef), Fwd(differential_form.WeightDef)),
							ByArith())
					}))))
	}),
})}

// CutOffVanishes — where the weight vanishes on all of W the cut-off is zero:
// ψ cut to W ∩ V is then the zero function.
var CutOffVanishes = cutOffVanishesThm{family.Add(registry.ProofEntry{
	Name: "CutOffVanishes",
	Key:  "prop_bdf53209738d551c",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀W V:set(A). " +
			"∀ψ:(A → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"∀x:A. x ∈ W ⇒ ψ(x) = &0"},
		Conclusion: "«cutOff»(V, W, ω) = «zero family»",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		W, V *Expr[Set[A]],
		ψ *Arrow[A, Real],
		ω *Expr[manifoldForm],
		vanishes Fact,
	) {
		weightZero := a.Have(
			"ψ cut to W ∩ V is the zero function",
			"normalize_on(W ∩ V, &0, ψ) = (λx:A. &0)",
			Funext(),
			BySets(vanishes, functions.NormalizeOnDef.At(a.TermAs[Set[A]]("W ∩ V"), a.TermAs[Real]("&0"), ψ)))
		a.Do(Funext())
		a.FixAs[chart]("c")
		a.FixAs[point]("y")
		a.FixAs[Fun2[Nat, Nat, Real]]("P")
		a.Show(
			"so the weighted form is zero, and so is its extension",
			Simp(Fwd(differential_form.ExtendZeroDef), Fwd(differential_form.WeightDef)),
			By(weightZero, real_ring.MulLeftZero))
	}),
})}

// CutOffRestrictionAtChart — the cut-off of the restriction to W ∩ V of a form ω
// on W is ψ times ω, at each compatible chart with domain in W and each
// coordinate of a point of the domain. In the image of the part of the domain
// in V, ω at the chart cut down to V is ω at the chart (differential_form.FormAtShrunkChart); off
// it the point lies outside V, where ψ vanishes.
var CutOffRestrictionAtChart = cutOffRestrictionAtChartThm{family.Add(registry.ProofEntry{
	Name: "CutOffRestrictionAtChart",
	Key:  "prop_c0873cdafe1efaca",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀W V:set(A). " +
			"∀ψ:(A → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀P:(num → num → real).",
		Hypotheses: []string{
			"W ∈ M.topology",
			"V ∈ M.topology",
			"∀x:A. x ∈ W ∧ x ∉ V ⇒ ψ(x) = &0",
			"manifold_form_on(open_submanifold(M, W), k, ω)",
			"compatible_chart(M, c)",
			"fst(c) ⊆ W",
		},
		Conclusion: "«cutOff»(V, W, manifold_form_restrict(M, W ∩ V, ω), c, y, P) = " +
			"ψ(inverse_on(fst(c), snd(c), y)) * ω(c, y, P)",
	}, func(
		a *Argument,
		manifold Fact,
		k *Expr[Nat],
		W, V *Expr[Set[A]],
		ψ *Arrow[A, Real],
		ω *Expr[manifoldForm],
		c *Expr[chart],
		y *Expr[point],
		P *Expr[Fun2[Nat, Nat, Real]],
		wOpen, vOpen, offV, form, compatible, inside Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		WV := a.TermAs[Set[A]]("W ∩ V")
		domain := a.TermAs[Set[A]]("fst(c)")
		coordinate := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
		cutDomain := a.TermAs[Set[A]]("fst(c) ∩ V")
		cut := a.TermAs[chart]("(fst(c) ∩ V, snd(c))")
		restricted := a.TermAs[manifoldForm]("manifold_form_restrict(M, W ∩ V, ω)")
		atlas := smooth_manifold.SmoothManifoldAtlas.Read(manifold)
		cutCompatible := a.Have(
			"c cut down to V is a compatible chart",
			"compatible_chart(M, (fst(c) ∩ V, snd(c)))",
			By(manifold, compatible, vOpen, At(smooth_manifold.CompatibleChartCut, M, c, V)))
		cutInside := a.Have(
			"its domain lies in W ∩ V and in W",
			"fst((fst(c) ∩ V, snd(c))) ⊆ W ∩ V ∧ fst((fst(c) ∩ V, snd(c))) ⊆ W",
			BySets(inside, pairs.Fst.At(cutDomain, coordinate)))
		restrictedAtCut := a.Have(
			"the restriction to W ∩ V keeps ω at c cut down to V",
			"manifold_form_restrict(M, W ∩ V, ω, (fst(c) ∩ V, snd(c))) = ω((fst(c) ∩ V, snd(c)))",
			By(cutCompatible, cutInside, At(differential_form.RestrictionAtInnerChart, M, WV, ω, cut)))
		shrunk := a.Have(
			"ω at c cut down to V is ω at c on the image of the cut domain",
			"ω((fst(c) ∩ V, snd(c))) = "+
				"normalize_on(image(snd(c), fst(c) ∩ V), λP:(num → num → real). &0, ω(c))",
			By(
				atlas,
				wOpen,
				compatible,
				inside,
				cutCompatible,
				cutInside,
				form,
				smooth_manifold.OpenCompatibleChart.At(M, W, c),
				smooth_manifold.OpenCompatibleChart.At(M, W, cut),
				At(differential_form.FormAtShrunkChart, a.Term("open_submanifold(M, W)"), k, ω, c, V)))
		atChart := At(CutOffAtChart, M, W, V, ψ, restricted, c)
		a.Cases(a.Term("y ∈ image(snd(c), fst(c) ∩ V)"))
		a.When(
			"y is the coordinate of a point of V, where both read ψ times ω at c",
			func(b *Argument, inCut Fact) {
				b.Show(
					"the cut-off is ψ times ω at the cut chart, which is ω at c there",
					By(
						manifold,
						wOpen,
						vOpen,
						compatible,
						inside,
						inCut,
						restrictedAtCut,
						shrunk,
						atChart,
						functions.NormalizeOnIn.At(
							b.TermAs[Set[point]]("image(snd(c), fst(c) ∩ V)"),
							b.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0"),
							b.TermAs[euclideanForm]("ω(c)"),
							y)))
			})
		a.Otherwise(
			"y is not the coordinate of a point of the domain of c in V, where the cut-off is zero",
			func(b *Argument, offCut Fact) {
				b.Cases(b.Term("y ∈ image(snd(c), fst(c))"))
				b.When(
					"y is the coordinate of a point of the domain off V, where ψ vanishes",
					func(e *Argument, inImage Fact) {
						zero := e.Have(
							"the point of y lies in W off V, so ψ is zero there",
							"ψ(inverse_on(fst(c), snd(c), y)) = &0",
							BySets(
								offCut,
								offV.At(e.Term("inverse_on(fst(c), snd(c), y)")),
								inImage,
								inside,
								functions.InverseOnIn.At(domain, coordinate, y),
								functions.InverseOnRight.At(domain, coordinate, y)))
						e.Show(
							"both sides are zero",
							By(manifold, wOpen, vOpen, compatible, inside, offCut, zero, atChart, real_ring.MulLeftZero))
					})
				b.Otherwise(
					"y is no coordinate of the domain of c, where ω at c vanishes",
					func(e *Argument, outside Fact) {
						subW := e.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W)")
						zero := e.Have(
							"ω at c, a form on the image of the domain, is zero off it",
							"ω(c, y, P) = &0",
							By(
								atlas,
								wOpen,
								compatible,
								inside,
								form,
								outside,
								smooth_manifold.OpenCompatibleChart.At(M, W, c),
								differential_form.FormOnDef.At(subW, k, ω),
								vec_form.FormOnDef.At(
									e.TermAs[Nat]("open_submanifold(M, W).dim"),
									k,
									e.TermAs[Set[point]]("image(snd(c), fst(c))"),
									e.TermAs[euclideanForm]("ω(c)"))))
						e.Show(
							"both sides are zero",
							By(manifold, wOpen, vOpen, compatible, inside, offCut, zero, atChart, real_ring.MulRightZero))
					})
			})
	}),
})}

// CutOffNatural — the cut-off commutes with restriction to an open W' inside W:
// at a compatible chart with domain in W' both sides read ψ times the form at
// the chart cut down to V (CutOffAtChart), the restriction to W' ∩ V keeping
// the form there, and two forms on W' that agree at its charts are equal.
var CutOffNatural = cutOffNaturalThm{family.Add(registry.ProofEntry{
	Name: "CutOffNatural",
	Key:  "prop_27041211e915f263",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀U W W' V:set(A). " +
			"∀ψ:(A → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"W ∈ M.topology",
			"W' ∈ M.topology",
			"V ∈ M.topology",
			"W' ⊆ W",
			"W ⊆ U",
			"smooth_manifold_function(open_submanifold(M, U), ψ)",
			"function_support(open_submanifold(M, U).topology, &0, ψ) ⊆ V",
			"manifold_form_on(open_submanifold(M, W ∩ V), k, ω)",
		},
		Conclusion: "manifold_form_restrict(M, W', «cutOff»(V, W, ω)) = " +
			"«cutOff»(V, W', manifold_form_restrict(M, W' ∩ V, ω))",
	}, func(
		a *Argument,
		manifold Fact,
		k *Expr[Nat],
		U, W, W2, V *Expr[Set[A]],
		ψ *Arrow[A, Real],
		ω *Expr[manifoldForm],
		uOpen, wOpen, w2Open, vOpen, inW, inU, smooth, supported, form Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		WV := a.TermAs[Set[A]]("W ∩ V")
		W2V := a.TermAs[Set[A]]("W' ∩ V")
		cutW := a.TermAs[manifoldForm]("«cutOff»(V, W, ω)")
		restricted := a.TermAs[manifoldForm]("manifold_form_restrict(M, W' ∩ V, ω)")
		left := a.TermAs[manifoldForm]("manifold_form_restrict(M, W', «cutOff»(V, W, ω))")
		right := a.TermAs[manifoldForm]("«cutOff»(V, W', manifold_form_restrict(M, W' ∩ V, ω))")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		places := a.Have(
			"W' ∩ V lies in W ∩ V and W' in U, both intersections open",
			"W' ∩ V ⊆ W ∩ V ∧ W' ⊆ U ∧ W ∩ V ∈ M.topology ∧ W' ∩ V ∈ M.topology",
			BySets(
				vOpen,
				w2Open,
				wOpen,
				inW,
				inU,
				topology,
				topological_space.InterOpen.At(T, W, V),
				topological_space.InterOpen.At(T, W2, V)))
		forms := a.Have(
			"both sides are forms on W'",
			"manifold_form_on(open_submanifold(M, W'), "+
				"    k, "+
				"    manifold_form_restrict(M, W', «cutOff»(V, W, ω))) ∧ "+
				"manifold_form_on(open_submanifold(M, W'), "+
				"    k, "+
				"    «cutOff»(V, W', manifold_form_restrict(M, W' ∩ V, ω)))",
			By(
				manifold,
				uOpen,
				vOpen,
				w2Open,
				wOpen,
				smooth,
				inW,
				inU,
				supported,
				places,
				form,
				At(CutOffForm, M, k, U, W, V, ψ, ω),
				At(CutOffForm, M, k, U, W2, V, ψ, restricted),
				At(differential_form.OpenSubsetFormRestrict, M, k, W, W2, cutW),
				At(differential_form.OpenSubsetFormRestrict, M, k, WV, W2V, ω)))
		agree := a.Have(
			"at each chart of W' both read ψ times ω at the chart cut down to V",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"c ∈ open_submanifold(M, W').atlas"},
				Conclusion: "manifold_form_restrict(M, W', «cutOff»(V, W, ω), c) = " +
					"«cutOff»(V, W', manifold_form_restrict(M, W' ∩ V, ω), c)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[chart]("c")
				inAtlas := b.Assume()
				cutDomain := b.TermAs[Set[A]]("fst(c) ∩ V")
				cut := b.TermAs[chart]("(fst(c) ∩ V, snd(c))")
				placed := b.Have(
					"c is compatible with M, its domain in W' and so in W",
					"compatible_chart(M, c) ∧ fst(c) ⊆ W' ∧ fst(c) ⊆ W",
					BySets(inAtlas, inW))
				cutCompatible := b.Have(
					"c cut down to V is compatible",
					"compatible_chart(M, (fst(c) ∩ V, snd(c)))",
					By(manifold, vOpen, placed, At(smooth_manifold.CompatibleChartCut, M, c, V)))
				cutInside := b.Have(
					"with its domain in W' ∩ V",
					"fst((fst(c) ∩ V, snd(c))) ⊆ W' ∩ V",
					BySets(placed, pairs.Fst.At(cutDomain, b.TermAs[Fun2[A, Nat, Real]]("snd(c)"))))
				b.Show(
					"the restriction to W' keeps the cut-off from W at "+
						"c, and the restriction to W' ∩ V keeps ω at the cut",
					By(
						manifold,
						vOpen,
						w2Open,
						wOpen,
						cutCompatible,
						cutInside,
						placed,
						At(differential_form.RestrictionAtInnerChart, M, W2, cutW, c),
						At(CutOffAtChart, M, W, V, ψ, ω, c),
						At(CutOffAtChart, M, W2, V, ψ, restricted, c),
						At(differential_form.RestrictionAtInnerChart, M, W2V, ω, cut)))
			}))
		a.Show(
			"two forms on W' that agree at its charts are equal",
			By(
				forms,
				agree,
				differential_form.FormExt.At(
					a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W')"), k, left, right)))
	}),
})}

// FormPartitionOperators — for a covering family S of an open U and a locally
// finite smooth partition of unity on U indexed by the sources of S, the
// weighted cut-offs are partition operators for the j-forms: each is linear
// (CutOffLinear) and carries forms to forms (CutOffForm), commutes with
// restriction (CutOffNatural), and near each point all but the finitely many
// members whose weights are somewhere not zero on a neighbourhood vanish there
// (CutOffVanishes), the partition read in the manifold
// (smooth_manifold.OpenSubmanifoldPartitionLocal). Where every member off a
// finite K vanishes on W, the weights of the members off K vanish at each
// point where the form does not (CutOffRestrictionAtChart), so the cut-offs
// over K sum to the form, the weights over K summing to one there
// (smooth_manifold.OpenSubmanifoldPartitionSum).
var FormPartitionOperators = formPartitionOperatorsThm{family.Add(registry.ProofEntry{
	Name: "FormPartitionOperators",
	Key:  "prop_1e5278b83f1ca409",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀j:num. " +
			"∀U:set(A). " +
			"∀S:set(morphism_triple(set(A), bool)). " +
			"∀φ:(set(A) → A → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"S ∈ open_site_coverage(M.topology, U)",
			"manifold_locally_finite_partition(open_submanifold(M, U), " +
				"    image(λf:morphism_triple(set(A), bool). f.source, S), " +
				"    φ)",
		},
		Conclusion: "open_partition_operators(real_ring, " +
			"    M.topology, " +
			"    λW:set(A). complex_module(de_rham_sheaf(M, W), j), " +
			"    «formRestrict»(j), " +
			"    U, " +
			"    S, " +
			"    «operators»)",
		Abbrev: Abbrev{
			{Name: "meeting", Text: "{f:morphism_triple(set(A), bool) | " +
				"    f ∈ S ∧ (∃y:A. y ∈ O ∧ φ(f.source, y) ≠ &0)}"},
			{Name: "nearSupports", Text: "{V:set(A) | " +
				"    V ∈ image(λf:morphism_triple(set(A), bool). f.source, S) ∧ (∃y:A. y ∈ O ∧ φ(V, y) ≠ &0)}"},
			{Name: "cutOffSum", Text: "module_sum( " +
				"    λα β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
				"    λc:prod(set(A), A → num → real). " +
				"    λy:(num → real). " +
				"    λP:(num → num → real). " +
				"        α(c, y, P) + β(c, y, P), " +
				"    «zero family», " +
				"    K, " +
				"    λf:morphism_triple(set(A), bool). " +
				"        «operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s)))"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		j *Expr[Nat],
		U *Expr[Set[A]],
		S *Expr[Set[openArrow]],
		φ *Arrow[Set[A], Fun[A, Real]],
		uOpen, covering, partition Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		source := a.TermAs[Fun[openArrow, Set[A]]]("λf:morphism_triple(set(A), bool). f.source")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		members := a.Have(
			"each member of S is the inclusion of an open set inside U",
			Statement{
				Binders:    "∀f:morphism_triple(set(A), bool).",
				Hypotheses: []string{"f ∈ S"},
				Conclusion: "f.source ∈ M.topology ∧ f.source ⊆ U ∧ f = «incl»(f.source, U)",
			},
			BySets(a.Simplified(covering, Fwd(open_site.OpenSiteCoverageDef)), category.MorphismTripleData.Ext))
		bySource := a.Have(
			"so a member of S is determined by its source",
			"injective_on(S, λf:morphism_triple(set(A), bool). f.source)",
			Simp(Fwd(functions.InjectiveOnDef)),
			By(members))
		cover := a.TermAs[Set[Set[A]]]("image(λf:morphism_triple(set(A), bool). f.source, S)")
		weighted := a.Have(
			"the weight of a member of S is smooth on U, supported in the "+
				"member's source, and not zero only at points of the source",
			Statement{
				Binders:    "∀f:morphism_triple(set(A), bool).",
				Hypotheses: []string{"f ∈ S"},
				Conclusion: "smooth_manifold_function(open_submanifold(M, U), φ(f.source)) ∧ " +
					"function_support(open_submanifold(M, U).topology, &0, φ(f.source)) ⊆ f.source ∧ " +
					"(∀z:A. z ∈ U ∧ φ(f.source, z) ≠ &0 ⇒ z ∈ f.source)",
			},
			Derive(func(b *Argument) {
				b.FixAs[openArrow]("f")
				inS := b.Assume()
				sourced := b.Have(
					"its source is a member of the cover",
					"f.source ∈ image(λf:morphism_triple(set(A), bool). f.source, S)",
					BySets(inS))
				b.Show(
					"so its weight is one of the partition's, read in M (OpenSubmanifoldPartitionSupport)",
					BySets(GroupPremises(
						manifold,
						uOpen,
						partition,
						sourced,
						smooth_manifold.OpenSubmanifoldPartitionSupport.At(M, U, cover, φ, b.TermAs[Set[A]]("f.source")))))
			}))
		local := a.Conjuncts(
			GroupPremises(
				manifold, uOpen, partition, smooth_manifold.OpenSubmanifoldPartitionLocal.At(M, U, cover, φ)),
			"near each point of U only finitely many weights are anywhere not zero",
			"a weight vanishes near each point of U outside its member",
			"the weights not zero at a point of U sum to one there")
		complexes := a.Have(
			"over each open set the forms are a cochain complex",
			"∀W:set(A). W ∈ M.topology ⇒ cochain_complex(real_ring, de_rham_sheaf(M, W))",
			By(manifold, DeRhamSheafCochainComplex))
		a.Show(
			"the weighted cut-offs are linear, natural, locally finite and sum to the identity",
			Simp(Fwd(open_site.OpenPartitionOperatorsDef)),
			SplitConjAll(
				Case(
					"each cut-off is a linear map from the j-forms on W ∩ f.source to those on W",
					Derive(func(b *Argument) {
						f := b.FixAs[openArrow]("f")
						W := b.FixAs[Set[A]]("W")
						given := b.Conjuncts(
							b.Assume(),
							"f is a member of S",
							"W is open",
							"W lies in U")
						V := b.TermAs[Set[A]]("f.source")
						weight := b.TermAs[Fun[A, Real]]("φ(f.source)")
						WV := b.TermAs[Set[A]]("W ∩ f.source")
						both := b.Have(
							"W ∩ f.source is open",
							"W ∩ f.source ∈ M.topology",
							By(given[0], given[1], topology, members.At(f), topological_space.InterOpen.At(T, W, V)))
						b.Show(
							"the cut-off is a linear map of forms",
							Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
							SplitConjAll(
								Case(
									"the j-forms on W ∩ f.source are a real module",
									By(both, complexes.At(WV), cochain_complex.CochainComplex)),
								Case(
									"so are the j-forms on W",
									By(given[1], complexes.At(W), cochain_complex.CochainComplex)),
								Case(
									"the cut-off of a form is a form",
									b.ForEach(func(u *Expr[manifoldForm]) Action {
										return By(
											manifold,
											uOpen,
											given[0],
											given[1],
											given[2],
											members.At(f),
											weighted.At(f),
											At(CutOffForm, M, j, U, W, V, weight, u))
									})),
								Case(
									"it carries a sum to the sum",
									By(At(CutOffLinear, M, W, V, weight))),
								Case(
									"and a multiple to the multiple",
									By(At(CutOffLinear, M, W, V, weight)))))
					})),
				Case(
					"each cut-off commutes with restriction",
					Derive(func(b *Argument) {
						f := b.FixAs[openArrow]("f")
						W := b.FixAs[Set[A]]("W")
						W2 := b.FixAs[Set[A]]("W'")
						s := b.FixAs[manifoldForm]("s")
						given := b.Assume()
						b.Show(
							"by CutOffNatural, the weight of f being smooth on U and supported in its source",
							By(
								manifold,
								uOpen,
								given,
								members.At(f),
								weighted.At(f),
								At(CutOffNatural, M, j, U, W, W2, b.Term("f.source"), b.Term("φ(f.source)"), s)))
					})),
				Case(
					"near each point of U all but finitely many cut-offs vanish",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						inU := b.Assume()
						O, near := b.UnpackAs[Set[A]](GroupPremises(inU, local[0].At(x)), "O")
						K := b.TermAs[Set[openArrow]]("«meeting»")
						nearSupports := b.TermAs[Set[Set[A]]]("«nearSupports»")
						sources := b.Have(
							"each member whose weight's support meets O lies in S, its source among those supports",
							"«meeting» ⊆ preimage_on(S, λf:morphism_triple(set(A), bool). f.source, «nearSupports») ∧ "+
								"«meeting» ⊆ S",
							BySets())
						finitely := b.Have(
							"so finitely many members meet O, a member being determined by its source",
							"finite(«meeting»)",
							By(
								near,
								sources,
								bySource,
								finite_set.FiniteImageInjGeneral.At(source, S, nearSupports),
								finite_set.FiniteSubset.At(
									K,
									b.TermAs[Set[openArrow]](
										"preimage_on(S, λf:morphism_triple(set(A), bool). f.source, «nearSupports»)"))))
						vanish := b.Have(
							"a member whose weight's support misses O has a cut-off vanishing on each open W' in O",
							Statement{
								Binders: "∀f:morphism_triple(set(A), bool). " +
									"∀W':set(A). " +
									"∀s:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
								Hypotheses: []string{
									"f ∈ S",
									"f ∉ «meeting»",
									"W' ∈ M.topology",
									"W' ⊆ O",
									"s ∈ " +
										"{ω:prod(set(A), A → num → real) → (num → real) → (num → num → real) → real | " +
										"    manifold_form_on(open_submanifold(M, W' ∩ f.source), j, ω)}",
								},
								Conclusion: "«operators»(f, W', s) = «zero family»",
							},
							Derive(func(e *Argument) {
								e.FixAs[openArrow]("f")
								W2 := e.FixAs[Set[A]]("W'")
								s := e.FixAs[manifoldForm]("s")
								given := e.Assume()
								zero := e.Have(
									"the weight of f vanishes on W', inside O",
									"∀z:A. z ∈ W' ⇒ φ(f.source, z) = &0",
									BySets(given))
								e.Show(
									"so its cut-off is zero",
									By(zero, At(CutOffVanishes, M, W2, e.Term("f.source"), e.Term("φ(f.source)"), s)))
							}))
						b.Take(O)
						b.Take(K)
						b.Show(
							"O and the members meeting it",
							By(near, sources, finitely, vanish))
					})),
				Case(
					"where the cut-offs off a finite K vanish on W, those over K sum to the identity",
					Derive(func(b *Argument) {
						W := b.FixAs[Set[A]]("W")
						K := b.FixAs[Set[openArrow]]("K")
						s := b.FixAs[manifoldForm]("s")
						given := b.Conjuncts(
							b.Assume(),
							"W is open",
							"W lies in U",
							"K is finite",
							"K lies in S",
							"the cut-offs of the members off K vanish on the open sets in W",
							"s is a j-form on W")
						subW := b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W)")
						forms := b.TermAs[Set[manifoldForm]](
							"{ω:prod(set(A), A → num → real) → (num → real) → (num → num → real) → real | " +
								"    manifold_form_on(open_submanifold(M, W), j, ω)}")
						plus := b.TermAs[Op[manifoldForm]](
							"λα β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
								"λc:prod(set(A), A → num → real). " +
								"λy:(num → real). " +
								"λP:(num → num → real). " +
								"    α(c, y, P) + β(c, y, P)")
						zeroForm := b.TermAs[manifoldForm](
							"«zero family»")
						pieces := b.TermAs[Fun[openArrow, manifoldForm]]("λf:morphism_triple(set(A), bool). " +
							"    «operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s))")
						total := b.TermAs[manifoldForm]("«cutOffSum»")
						restricted := b.Have(
							"the restriction of s to W ∩ f.source is a j-form there, for each member f",
							Statement{
								Binders:    "∀f:morphism_triple(set(A), bool).",
								Hypotheses: []string{"f ∈ S"},
								Conclusion: "manifold_form_on(open_submanifold(M, W ∩ f.source), " +
									"    j, " +
									"    manifold_form_restrict(M, W ∩ f.source, s))",
							},
							Derive(func(e *Argument) {
								f := e.FixAs[openArrow]("f")
								inS := e.Assume()
								V := e.TermAs[Set[A]]("f.source")
								WV := e.TermAs[Set[A]]("W ∩ f.source")
								placed := e.Have(
									"W ∩ f.source is open, inside W",
									"W ∩ f.source ∈ M.topology ∧ W ∩ f.source ⊆ W",
									BySets(inS, given[0], topology, members.At(f), topological_space.InterOpen.At(T, W, V)))
								e.Show(
									"a form on W restricts to a form on the open W ∩ f.source",
									By(
										manifold,
										given[0],
										given[5],
										placed,
										At(differential_form.OpenSubsetFormRestrict, M, j, W, WV, s)))
							}))
						pieceForms := b.Have(
							"each piece is a j-form on W",
							Statement{
								Binders:    "∀f:morphism_triple(set(A), bool).",
								Hypotheses: []string{"f ∈ S"},
								Conclusion: "manifold_form_on(open_submanifold(M, W), " +
									"    j, " +
									"    «operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s)))",
							},
							Derive(func(e *Argument) {
								f := e.FixAs[openArrow]("f")
								inS := e.Assume()
								V := e.TermAs[Set[A]]("f.source")
								e.Show(
									"the cut-off of the restriction of s is a form on W",
									By(
										manifold,
										uOpen,
										inS,
										given[0],
										given[1],
										members.At(f),
										weighted.At(f),
										restricted.At(f),
										At(CutOffForm,
											M,
											j,
											U,
											W,
											V,
											e.Term("φ(f.source)"),
											e.Term("manifold_form_restrict(M, W ∩ f.source, s)"))))
							}))
						piecesIn := b.Have(
							"so each piece over K is a j-form on W",
							Statement{
								Binders:    "∀f:morphism_triple(set(A), bool).",
								Hypotheses: []string{"f ∈ K"},
								Conclusion: "«operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s)) ∈ " +
									"{ω:prod(set(A), A → num → real) → (num → real) → (num → num → real) → real | " +
									"    manifold_form_on(open_submanifold(M, W), j, ω)}",
							},
							BySets(given[3], pieceForms))
						moduleW := b.Have(
							"the j-forms on W are a real module",
							"module_on(real_ring, complex_module(de_rham_sheaf(M, W), j))",
							By(given[0], complexes.At(W), cochain_complex.CochainComplex))
						monoid := b.Have(
							"so they are a commutative monoid under the pointwise sum, with the zero family",
							"comm_monoid_on(complex_module(de_rham_sheaf(M, W), j).carrier, "+
								"    complex_module(de_rham_sheaf(M, W), j).add, "+
								"    complex_module(de_rham_sheaf(M, W), j).zero)",
							By(moduleW, module.AddMonoidOn))
						totalForm := b.Have(
							"the sum over K is a j-form on W",
							"«cutOffSum» ∈ "+
								"{ω:prod(set(A), A → num → real) → (num → real) → (num → num → real) → real | "+
								"    manifold_form_on(open_submanifold(M, W), j, ω)}",
							By(given[2], monoid, piecesIn, finite_sum.ModuleSumIn.At(forms, plus, zeroForm, K, pieces)))
						agree := b.Have(
							"at each chart of W the sum over K reads s",
							"∀c:prod(set(A), A → num → real). c ∈ open_submanifold(M, W).atlas ⇒ «cutOffSum»(c) = s(c)",
							Derive(func(e *Argument) {
								c := e.FixAs[chart]("c")
								inAtlas := e.Assume()
								placed := e.Have(
									"c is compatible with M, its domain in W",
									"compatible_chart(M, c) ∧ fst(c) ⊆ W",
									BySets(inAtlas))
								e.Do(Funext())
								y := e.FixAs[point]("y")
								P := e.FixAs[Fun2[Nat, Nat, Real]]("P")
								x := e.TermAs[A]("inverse_on(fst(c), snd(c), y)")
								read := e.TermAs[Fun[manifoldForm, Real]](
									"λα:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). α(c, y, P)")
								evaluated := e.Have(
									"read at c, y and P the sum over K is the sum of the readings",
									"«cutOffSum»(c, y, P) = "+
										"sum(K, "+
										"    λf:morphism_triple(set(A), bool). "+
										"        «operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s), c, y, P))",
									By(
										given[2],
										monoid,
										piecesIn,
										finite_sum.ModuleSumMonoidHomomorphism.At(
											forms,
											plus,
											zeroForm,
											e.TermAs[Op[Real]]("real_add"),
											e.TermAs[Real]("&0"),
											read,
											K,
											pieces),
										real_sum.RealModuleSum.At(
											e.TermAs[Fun[openArrow, Real]]("λf:morphism_triple(set(A), bool). "+
												"    «operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s), c, y, P)"),
											K)))
								termwise := e.Have(
									"each reading is the member's weight at the point of y times s",
									Statement{
										Binders:    "∀f:morphism_triple(set(A), bool).",
										Hypotheses: []string{"f ∈ S"},
										Conclusion: "«operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s), c, y, P) = " +
											"φ(f.source, inverse_on(fst(c), snd(c), y)) * s(c, y, P)",
									},
									Derive(func(g *Argument) {
										f := g.FixAs[openArrow]("f")
										inS := g.Assume()
										offSource := g.Have(
											"the weight of f vanishes at the points of W off its source",
											"∀z:A. z ∈ W ∧ z ∉ f.source ⇒ φ(f.source, z) = &0",
											BySets(inS, given[1], weighted.At(f)))
										g.Show(
											"by CutOffRestrictionAtChart",
											By(
												manifold,
												inS,
												given[0],
												given[5],
												placed,
												offSource,
												members.At(f),
												At(CutOffRestrictionAtChart,
													M,
													j,
													W,
													g.Term("f.source"),
													g.Term("φ(f.source)"),
													s,
													c,
													y,
													P)))
									}))
								overK := e.Have(
									"in particular over K",
									Statement{
										Binders:    "∀f:morphism_triple(set(A), bool).",
										Hypotheses: []string{"f ∈ K"},
										Conclusion: "«operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s), c, y, P) = " +
											"φ(f.source, inverse_on(fst(c), snd(c), y)) * s(c, y, P)",
									},
									BySets(given[3], termwise))
								e.Cases(e.Term("s(c, y, P) = &0"))
								e.When(
									"where s vanishes every reading does",
									func(g *Argument, zero Fact) {
										g.Show(
											"the sum of zeros is zero",
											By(
												evaluated,
												zero,
												overK,
												real_ring.MulRightZero,
												real_sum.EqZero.At(K,
													g.TermAs[Fun[openArrow, Real]]("λf:morphism_triple(set(A), bool). "+
														"    «operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s), c, y, P)"))))
									})
								e.Otherwise(
									"where s does not vanish the weights over K sum to one",
									func(g *Argument, nonzero Fact) {
										inImage := g.Have(
											"s at c, a form on the image of the domain, is zero off it, so y is a coordinate of the domain",
											"y ∈ image(snd(c), fst(c))",
											By(
												nonzero,
												given[0],
												given[5],
												placed,
												smooth_manifold.SmoothManifoldAtlas.Read(manifold),
												smooth_manifold.OpenCompatibleChart.At(M, W, c),
												differential_form.FormOnDef.At(subW, j, s),
												vec_form.FormOnDef.At(
													g.TermAs[Nat]("open_submanifold(M, W).dim"),
													j,
													g.TermAs[Set[point]]("image(snd(c), fst(c))"),
													g.TermAs[euclideanForm]("s(c)"))))
										inU := g.Have(
											"so the point of y lies in the domain of c, in W, in U",
											"inverse_on(fst(c), snd(c), y) ∈ U",
											BySets(
												inImage,
												placed,
												given[1],
												functions.InverseOnIn.At(
													g.TermAs[Set[A]]("fst(c)"),
													g.TermAs[Fun2[A, Nat, Real]]("snd(c)"),
													y)))
										outside := g.Have(
											"the weight of each member off K vanishes at the point of y",
											"∀f:morphism_triple(set(A), bool). f ∈ S ∧ f ∉ K ⇒ φ(f.source, inverse_on(fst(c), snd(c), y)) = &0",
											Derive(func(h *Argument) {
												f := h.FixAs[openArrow]("f")
												off := h.Assume()
												killed := h.Have(
													"its cut-off of the restriction of s vanishes on W, so it reads the weight times s as zero",
													"φ(f.source, inverse_on(fst(c), snd(c), y)) * s(c, y, P) = &0",
													By(
														off,
														given[0],
														restricted.At(f),
														termwise.At(f),
														set_order.SubsetRefl.At(W),
														given[4].At(f, W, h.Term("manifold_form_restrict(M, W ∩ f.source, s)"))))
												h.Show(
													"s not being zero there, the weight is",
													ByArith(killed, nonzero))
											}))
										throughSources := g.Have(
											"the weight at the point, read through the sources, is the weight of each member there",
											"(λV:set(A). φ(V, inverse_on(fst(c), snd(c), y))) ∘ "+
												"(λf:morphism_triple(set(A), bool). f.source) = "+
												"(λf:morphism_triple(set(A), bool). φ(f.source, inverse_on(fst(c), snd(c), y)))",
											Funext(),
											By(functions.ComposeApply))
										reindexed := g.Have(
											"the weights over K are the weights over their sources",
											"sum(K, λf:morphism_triple(set(A), bool). φ(f.source, inverse_on(fst(c), snd(c), y))) = "+
												"Σ_{V∈image(λf:morphism_triple(set(A), bool). f.source, K)} φ(V, inverse_on(fst(c), snd(c), y))",
											By(
												given[3],
												bySource,
												functions.InjectiveOnSubset.At(source, K, S),
												throughSources,
												real_sum.Image.At(
													K, source, g.TermAs[Fun[Set[A], Real]]("λV:set(A). φ(V, inverse_on(fst(c), snd(c), y))"))))
										covered := g.Have(
											"a member of the cover whose weight is not zero at the point is the source of a member in K",
											Statement{
												Binders: "∀V:set(A).",
												Hypotheses: []string{
													"V ∈ image(λf:morphism_triple(set(A), bool). f.source, S)",
													"φ(V, inverse_on(fst(c), snd(c), y)) ≠ &0",
												},
												Conclusion: "V ∈ image(λf:morphism_triple(set(A), bool). f.source, K)",
											},
											Derive(func(h *Argument) {
												h.FixAs[Set[A]]("V")
												cover := h.Assume()
												f, isSource := h.ObtainAs[openArrow](
													"V is the source of a member f of S",
													"∃f:morphism_triple(set(A), bool). V = f.source ∧ f ∈ S",
													By(cover, set_basic.InImage))
												inK := h.Have(
													"the weight of f is not zero at the point, so f lies in K",
													"f ∈ K",
													By(Normalized, cover, isSource, outside.At(f)))
												h.Show(
													"so V is the source of a member of K",
													By(isSource, inK, set_basic.InImage))
											}))
										imageK := g.TermAs[Set[Set[A]]]("image(λf:morphism_triple(set(A), bool). f.source, K)")
										sourcesOfK := g.Have(
											"the sources of K are sources of S",
											"image(λf:morphism_triple(set(A), bool). f.source, K) ⊆ "+
												"image(λf:morphism_triple(set(A), bool). f.source, S)",
											By(given[3], set_image.ImageSubset.At(source, K, S)))
										one := g.Have(
											"so the weights over K sum to one at the point, their sources "+
												"holding every member of the cover whose weight is not zero there",
											"sum(K, λf:morphism_triple(set(A), bool). φ(f.source, inverse_on(fst(c), snd(c), y))) = &1",
											By(
												reindexed,
												GroupPremises(
													manifold,
													uOpen,
													partition,
													sourcesOfK,
													inU,
													covered,
													smooth_manifold.OpenSubmanifoldPartitionSum.At(M, U, cover, φ, imageK, x))))
										summed := g.Have(
											"the sum of the readings is the sum of the weights times s",
											"sum(K, "+
												"    λf:morphism_triple(set(A), bool). "+
												"        «operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s), c, y, P)) = "+
												"sum(K, λf:morphism_triple(set(A), bool). φ(f.source, inverse_on(fst(c), snd(c), y))) * s(c, y, P)",
											By(
												overK,
												real_sum.Congruence.At(K,
													g.TermAs[Fun[openArrow, Real]]("λf:morphism_triple(set(A), bool). "+
														"    «operators»(f, W, manifold_form_restrict(M, W ∩ f.source, s), c, y, P)"),
													g.TermAs[Fun[openArrow, Real]]("λf:morphism_triple(set(A), bool). "+
														"    φ(f.source, inverse_on(fst(c), snd(c), y)) * s(c, y, P)")),
												real_sum.ScalarRight.At(
													g.TermAs[Real]("s(c, y, P)"),
													g.TermAs[Fun[openArrow, Real]]("λf:morphism_triple(set(A), bool). "+
														"    φ(f.source, inverse_on(fst(c), snd(c), y))"),
													K)))
										g.Show(
											"so the sum over K reads one times s",
											ByArith(evaluated, summed, one))
									})
							}))
						b.Show(
							"two j-forms on W that agree at its charts are equal",
							By(totalForm, given[5], agree, differential_form.FormExt.At(subW, j, total, s)))
					}))))
	}),
})}

// DifferentialFormSheafAcyclic — the sheaf of forms of each degree has no
// sheaf cohomology in positive degrees over any open set: a smooth partition of
// unity subordinate to a cover cuts a form into pieces supported in its members.
// The forms are a sheaf of real modules (FormRestrictionModules for the
// presheaf of modules, FormSiteSheaf for the gluing); on a covering family of
// an open U the partition of unity on the open submanifold U indexed by the
// sources (smooth_manifold.OpenSubmanifoldPartition) gives partition operators
// (FormPartitionOperators), and open_site.FineSheafAcyclic concludes.
var DifferentialFormSheafAcyclic = differentialFormSheafAcyclicThm{family.Add(registry.ProofEntry{
	Name: "DifferentialFormSheafAcyclic",
	Key:  "prop_e988f57e2ea20525",
	Reading: "Acyclic over every open set and in every degree j, the points of the site " +
		"being the points of the manifold; only the real-linear structure of the forms and their " +
		"restrictions is read, no action of functions. The partition is the source-indexed one, " +
		"which asks nothing of S: the empty family of ∅ and members with empty source are allowed.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀j:num.",
		Conclusion: "sheaf_acyclic(real_ring, " +
			"    open_site(M.topology), " +
			"    ⋃M.topology, " +
			"    open_site_lifts, " +
			"    «push», " +
			"    λW:set(A). complex_module(de_rham_sheaf(M, W), j), " +
			"    «formRestrict»(j))",
	}, func(a *Argument, manifold Fact, j *Expr[Nat]) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		sheaf := a.Have(
			"the j-forms are a sheaf of real modules on the open site",
			"module_site_sheaf(real_ring, "+
				"    open_site(M.topology), "+
				"    open_site_coverage(M.topology), "+
				"    λW:set(A). complex_module(de_rham_sheaf(M, W), j), "+
				"    «formRestrict»(j))",
			By(manifold, site.ModuleSiteSheafDef, At(FormRestrictionModules, M, j), At(FormSiteSheaf, M, j)))
		operators := a.Have(
			"every covering family of an open set has partition operators",
			Statement{
				Binders:    "∀U:set(A). ∀S:set(morphism_triple(set(A), bool)).",
				Hypotheses: []string{"U ∈ M.topology", "S ∈ open_site_coverage(M.topology, U)"},
				Conclusion: "∃e:(morphism_triple(set(A), bool) → " +
					"        set(A) → " +
					"        (prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
					"        prod(set(A), A → num → real) → " +
					"        (num → real) → " +
					"        (num → num → real) → " +
					"        real). " +
					"    open_partition_operators(real_ring, " +
					"        M.topology, " +
					"        λW:set(A). complex_module(de_rham_sheaf(M, W), j), " +
					"        «formRestrict»(j), " +
					"        U, " +
					"        S, " +
					"        e)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				S := b.FixAs[Set[openArrow]]("S")
				assumed := b.Assume()
				given := b.Conjuncts(
					assumed,
					"U is open",
					"S covers U")
				sources := b.Conjuncts(
					b.Have(
						"the sources of S are open sets covering U",
						"image(λf:morphism_triple(set(A), bool). f.source, S) ⊆ M.topology ∧ "+
							"⋃image(λf:morphism_triple(set(A), bool). f.source, S) = U",
						BySets(b.Simplified(given[1], Fwd(open_site.OpenSiteCoverageDef)))),
					"the sources are open",
					"they cover U")
				φ, partition := b.ObtainAs[Fun[Set[A], Fun[A, Real]]](
					"a locally finite smooth partition of unity on the open submanifold U, indexed by the sources of S",
					"∃φ:(set(A) → A → real). "+
						"    manifold_locally_finite_partition(open_submanifold(M, U), "+
						"        image(λf:morphism_triple(set(A), bool). f.source, S), "+
						"        φ)",
					By(GroupPremises(
						manifold,
						given[0],
						sources[0],
						sources[1],
						smooth_manifold.OpenSubmanifoldPartition.At(
							M,
							U,
							b.TermAs[Set[Set[A]]]("image(λf:morphism_triple(set(A), bool). f.source, S)")))))
				b.Take(b.Term("«operators»"))
				b.Show(
					"the weighted cut-offs of that partition",
					By(manifold, assumed, partition, At(FormPartitionOperators, M, j, U, S, φ)))
			}))
		a.Show(
			"a sheaf with partition operators on every covering family is acyclic",
			By(
				sheaf,
				operators,
				topology,
				At(open_site.FineSheafAcyclic,
					a.Term("real_ring"),
					T,
					a.Term("λW:set(A). complex_module(de_rham_sheaf(M, W), j)"),
					a.Term("«formRestrict»(j)"))))
	}),
})}
