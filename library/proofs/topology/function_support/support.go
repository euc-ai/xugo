// Closed supports control restriction, zero extension and composition.

package function_support

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SupportClosed — the support of a function is closed in its domain.
var SupportClosed = supportClosedThm{family.Add(registry.ProofEntry{
	Name: "SupportClosed",
	Key:  "prop_4d0c54d13e5a0854",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀z:B. ∀f:(A → B).",
		Hypotheses: []string{"is_topology(T)"},
		Conclusion: "closed_in(T, function_support(T, z, f))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		z *Expr[B],
		f *Arrow[A, B],
		topology topological_space.IsTopologyFact[on.T],
	) {
		nonzero := a.TermAs[Set[A]]("{x:A | x ∈ ⋃T ∧ f(x) ≠ z}")
		inSpace := a.Have(
			"the nonzero locus lies in the space",
			"{x:A | x ∈ ⋃T ∧ f(x) ≠ z} ⊆ ⋃T",
			BySets())
		a.Show(
			"its closure is closed in T",
			Simp(Fwd(SupportDef)),
			By(inSpace, topological_space.ClosureClosed.Read(topology).At(nonzero)))
	}),
})}

// SupportInsideCompact — a support inside a compact set is compact: it is
// closed (SupportClosed), and a closed subset of a compact set is compact.
var SupportInsideCompact = supportInsideCompactThm{family.Add(registry.ProofEntry{
	Name: "SupportInsideCompact",
	Key:  "prop_62cfb315f6c67850",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀z:B. ∀f:(A → B). ∀K:set(A).",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, K)",
			"function_support(T, z, f) ⊆ K",
		},
		Conclusion: "compact_in(T, function_support(T, z, f))",
	},
		func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			z *Expr[B],
			f *Arrow[A, B],
			K *Expr[Set[A]],
			hypotheses Fact,
		) {
			a.Show(
				"the support is closed and lies in the compact K",
				By(
					hypotheses,
					SupportClosed.At(T, z, f),
					compact.ClosedSubsetCompact.At(T, K, a.TermAs[Set[A]]("function_support(T, z, f)"))))
		}),
})}

var SupportEmpty = supportEmptyThm{family.Add(registry.ProofEntry{
	Name: "SupportEmpty",
	Key:  "prop_301b486c6aa49a64",
	Deps: []registry.EntryLike{
		SupportDef,
		topological_space.SubsetClosure,
		topological_space.ClosureEmpty,
	},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)). ∀z:B. ∀f:(A → B).",
		Hypotheses: []string{"is_topology(T)"},
		Conclusion: "function_support(T, z, f) = ∅ ⇔ (∀x:A. x ∈ ⋃T ⇒ f(x) = z)",
	},
		"If the support is empty, the nonzero locus contained in it is empty. Conversely a "+
			"function equal to z on the carrier has empty nonzero locus, whose closure is empty."),
})}

var SupportCongruence = supportCongruenceThm{family.Add(registry.ProofEntry{
	Name: "SupportCongruence",
	Key:  "prop_457bef7030d4bb6c",
	Deps: []registry.EntryLike{SupportDef},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)). ∀z:B. ∀f g:(A → B).",
		Hypotheses: []string{"∀x:A. x ∈ ⋃T ⇒ f(x) = g(x)"},
		Conclusion: "function_support(T, z, f) = function_support(T, z, g)",
	},
		"Agreement on the carrier identifies the two guarded nonzero loci before "+
			"taking closure. No topology axiom or agreement outside the carrier is needed."),
})}

// SupportOutside — off its support, a function takes the distinguished
// value at each point of the space.
var SupportOutside = supportOutsideThm{family.Add(registry.ProofEntry{
	Name:    "SupportOutside",
	Key:     "prop_a78c805c8f2d9833",
	Reading: "The inclusion of the nonzero locus in its closure holds for every family T.",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀z:B. ∀f:(A → B). ∀x:A.",
		Hypotheses: []string{"x ∈ ⋃T", "x ∉ function_support(T, z, f)"},
		Conclusion: "f(x) = z",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		z *Expr[B],
		f *Arrow[A, B],
		x *Expr[A],
		inSpace, offSupport Fact,
	) {
		nonzero := a.TermAs[Set[A]]("{y:A | y ∈ ⋃T ∧ f(y) ≠ z}")
		offClosure := a.Simplified(offSupport, Fwd(SupportDef))
		a.Show(
			"a carrier point outside the closure has value z",
			By(inSpace, offClosure, topological_space.SubsetClosure.At(T, nonzero), set_basic.SubsetDef))
	}),
})}

// SupportClosedBound — a closed set contains the support if the function
// takes the distinguished value everywhere outside that set in the space.
var SupportClosedBound = supportClosedBoundThm{family.Add(registry.ProofEntry{
	Name: "SupportClosedBound",
	Key:  "prop_c27e372907cb82a5",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀z:B. ∀f:(A → B). ∀K:set(A).",
		Hypotheses: []string{"closed_in(T, K)", "∀x:A. x ∈ ⋃T ∧ x ∉ K ⇒ f(x) = z"},
		Conclusion: "function_support(T, z, f) ⊆ K",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		z *Expr[B],
		f *Arrow[A, B],
		K *Expr[Set[A]],
		closed, vanishes Fact,
	) {
		nonzero := a.TermAs[Set[A]]("{x:A | x ∈ ⋃T ∧ f(x) ≠ z}")
		inside := a.Have(
			"each point of the nonzero locus belongs to K",
			"{x:A | x ∈ ⋃T ∧ f(x) ≠ z} ⊆ K",
			BySets(vanishes))
		a.Show(
			"K is closed and contains the nonzero locus, so it contains its closure",
			Simp(Fwd(SupportDef)),
			By(closed, inside, topological_space.ClosureMinimal.At(T, nonzero, K)))
	}),
})}

// SupportRestrictOpen — restricting to an open subspace intersects the
// support with that open set.
var SupportRestrictOpen = supportRestrictOpenThm{family.Add(registry.ProofEntry{
	Name: "SupportRestrictOpen",
	Key:  "prop_661feb03a0f44fa2",
	Reading: "Intersecting an ambient neighborhood with the open U " +
		"gives another ambient open neighborhood of each point it contains.",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀z:B. ∀f:(A → B). ∀U:set(A).",
		Hypotheses: []string{"is_topology(T)", "U ∈ T"},
		Conclusion: "function_support(subtopology(T, U), z, f) = U ∩ function_support(T, z, f)",
		Abbrev: Abbrev{
			{Name: "nonzero", Text: "{x:A | x ∈ ⋃T ∧ f(x) ≠ z}"},
			{Name: "trace", Text: "U ∩ «nonzero»"},
		},
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		z *Expr[B],
		f *Arrow[A, B],
		U *Expr[Set[A]],
		topology topological_space.IsTopologyFact[on.T],
		open Fact,
	) {
		nonzero := a.TermAs[Set[A]]("«nonzero»")
		trace := a.TermAs[Set[A]]("«trace»")
		locus := a.Have(
			"the nonzero locus in the subspace is the trace of the ambient locus",
			"{x:A | x ∈ ⋃subtopology(T, U) ∧ f(x) ≠ z} = «trace»",
			BySets(open, topological_space.SubtopologySpaceOfOpen.At(T, U)))
		bounds := a.Conjuncts(
			a.Have(
				"the nonzero loci lie in their respective carriers",
				"«trace» ⊆ ⋃T ∩ U ∧ «trace» ⊆ «nonzero» ∧ «nonzero» ⊆ ⋃T",
				BySets()),
			"the trace lies in the subspace carrier",
			"the trace lies in the ambient locus",
			"the ambient locus lies in the space")
		relativeClosure := a.Have(
			"the subspace closure of the trace is its ambient closure cut by U",
			"closure(subtopology(T, U), «trace») = closure(T, «trace») ∩ U",
			By(bounds[0], topological_space.ClosureSubtopology.Read(topology).At(U, trace)))
		contained := a.Have(
			"the trace closure lies in the closure of the original locus",
			"closure(T, «trace») ⊆ closure(T, «nonzero»)",
			By(bounds[1], topological_space.ClosureMono.At(T, trace, nonzero)))
		local := a.Have(
			"openness puts every ambient closure point in U in the closure of the trace",
			"U ∩ closure(T, «nonzero») ⊆ closure(T, «trace»)",
			By(
				bounds[2],
				topological_space.OpenInterClosure.Read(topology).At(a.MemberOf[on.T](U, open), nonzero)))
		a.Show(
			"the relative closure consists exactly of the ambient support points in U",
			Simp(Fwd(SupportDef), Fwd(locus), Fwd(relativeClosure)),
			BySets(DenotedAs("ambientLocus", nonzero), contained, local))
	}),
})}

var SupportExtendZero = supportExtendZeroThm{family.Add(registry.ProofEntry{
	Name: "SupportExtendZero",
	Key:  "prop_803e436040c4a5b6",
	Reading: "Being closed only in U does not suffice. Ambient closedness of " +
		"the subspace support keeps all extension-boundary points outside it; " +
		"compact support in U supplies this condition in a Hausdorff ambient space.",
	Deps: []registry.EntryLike{
		SupportDef,
		SupportClosedBound,
		topological_space.ClosureSubtopology,
		topological_space.ClosureIdempotent,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀z:B. ∀f:(A → B). ∀U:set(A).",
		Hypotheses: []string{
			"is_topology(T)",
			"U ∈ T",
			"closed_in(T, function_support(subtopology(T, U), z, f))",
		},
		Conclusion: "function_support(T, z, normalize_on(U, z, f)) = " +
			"function_support(subtopology(T, U), z, f)",
	},
		"The extended function has exactly the nonzero locus of the restriction. Its subspace closure "+
			"is already closed in the ambient space, so taking the ambient closure adds no boundary points."),
})}

// SupportProduct — if either distinguished input forces the distinguished
// output, the combined function is supported in both input supports.
var SupportProduct = supportProductThm{family.Add(registry.ProofEntry{
	Name: "SupportProduct",
	Key:  "prop_8638ae63014e9e89",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀z:B. ∀w:C. ∀v:D. ∀f:(A → B). ∀g:(A → C). ∀h:(B → C → D).",
		Hypotheses: []string{"∀b:B. h(b, w) = v", "∀c:C. h(z, c) = v"},
		Conclusion: "function_support(T, v, λx:A. h(f(x), g(x))) ⊆ " +
			"function_support(T, z, f) ∩ function_support(T, w, g)",
		Abbrev: Abbrev{
			{Name: "combined locus", Text: "{x:A | x ∈ ⋃T ∧ h(f(x), g(x)) ≠ v}"},
			{Name: "left locus", Text: "{x:A | x ∈ ⋃T ∧ f(x) ≠ z}"},
			{Name: "right locus", Text: "{x:A | x ∈ ⋃T ∧ g(x) ≠ w}"},
		},
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		z *Expr[B],
		w *Expr[C],
		v *Expr[D],
		f *Arrow[A, B],
		g *Arrow[A, C],
		h *Arrow2[B, C, D],
		absorbsRight, absorbsLeft Fact,
	) {
		combined := a.TermAs[Set[A]]("«combined locus»")
		left := a.TermAs[Set[A]]("«left locus»")
		right := a.TermAs[Set[A]]("«right locus»")
		nonzero := a.Have(
			"both inputs are nonzero wherever the output is nonzero",
			"∀x:A. x ∈ «combined locus» ⇒ x ∈ «left locus» ∧ x ∈ «right locus»",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inCombined := b.Assume()
				b.Show(
					"either distinguished input would give the distinguished output",
					By(Normalized, inCombined, absorbsLeft.At(g.Apply(x)), absorbsRight.At(f.Apply(x))))
			}))
		leftInclusion := a.Have(
			"the combined nonzero locus lies in the first nonzero locus",
			"«combined locus» ⊆ «left locus»",
			BySets(nonzero))
		rightInclusion := a.Have(
			"the combined nonzero locus lies in the second nonzero locus",
			"«combined locus» ⊆ «right locus»",
			BySets(nonzero))
		leftClosure := a.Have(
			"closure preserves the first inclusion",
			"closure(T, «combined locus») ⊆ closure(T, «left locus»)",
			By(leftInclusion, topological_space.ClosureMono.At(T, combined, left)))
		rightClosure := a.Have(
			"closure preserves the second inclusion",
			"closure(T, «combined locus») ⊆ closure(T, «right locus»)",
			By(rightInclusion, topological_space.ClosureMono.At(T, combined, right)))
		a.Show(
			"the combined support lies in both input supports",
			Simp(Fwd(SupportDef)),
			BySets(leftClosure, rightClosure))
	}),
})}

var SupportPullback = supportPullbackThm{family.Add(registry.ProofEntry{
	Name: "SupportPullback",
	Key:  "prop_ef0dd28b10489c4",
	Deps: []registry.EntryLike{
		SupportOutside,
		SupportClosed,
		SupportClosedBound,
		continuous.ClosedPreimage,
	},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)). ∀S:set(set(B)). ∀z:C. ∀f:(A → B). ∀g:(B → C).",
		Hypotheses: []string{"is_topology(T)", "is_topology(S)", "continuous_map(T, S, f)"},
		Conclusion: "function_support(T, z, g ∘ f) ⊆ preimage_on(⋃T, f, function_support(S, z, g))",
	},
		"Continuity makes the carrier-relative preimage of the closed target support closed. Carrier "+
			"preservation and SupportOutside make the composite equal to z outside this preimage."),
})}

var SupportHomeomorphism = supportHomeomorphismThm{family.Add(registry.ProofEntry{
	Name: "SupportHomeomorphism",
	Key:  "prop_4f5074e2eabc2402",
	Deps: []registry.EntryLike{
		SupportPullback,
		SupportCongruence,
		continuous.HomeomorphismInverse,
		continuous.HomeomorphismContinuous,
	},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)). ∀S:set(set(B)). ∀z:C. ∀f:(A → B). ∀g:(B → C).",
		Hypotheses: []string{"is_topology(T)", "is_topology(S)", "homeomorphic_map(T, S, f)"},
		Conclusion: "function_support(T, z, g ∘ f) = preimage_on(⋃T, f, function_support(S, z, g))",
	},
		"Apply SupportPullback to the homeomorphism and its inverse. Their inverse equations on "+
			"the carriers identify the twice-composed function with g and give the reverse inclusion."),
})}
