// words.go — a choice of labels of a tensor on J is one of its words on J, and a word reads a
// label of the tensor at every site.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteScalarDef — the scalar c as a tensor: the label `λk. 0` at every
// site and the coefficient c at the one choice of labels. At c the ring's
// one it is the unit tensor.
var SiteScalarDef = siteScalarDefThm{family.Define(registry.DefEntry{
	Name:  "SiteScalarDef",
	Key:   "prop_d77258d7e92b1290",
	Const: "site_scalar",
	Type:  "ring_ops(A) → A → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀c:A. " +
			"    site_scalar(R, c) = " +
			"    site_tensor_of(λs:B. {λk:num. 0}, λy:(B → num → num). COND(y = (λs:B. λk:num. 0), c, R.zero))",
	},
})}

// SiteWordDef — the basis tensor of the format L at the word w: the labels
// L(s) at each site s, and coefficient one at the choice of labels w and
// zero at every other.
var SiteWordDef = siteWordDefThm{family.Define(registry.DefEntry{
	Name:  "SiteWordDef",
	Key:   "prop_a06b09d20445b152",
	Const: "site_word",
	Type:  "ring_ops(A) → (B → set(num → num)) → (B → num → num) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀L:(B → set(num → num)). ∀w:(B → num → num). " +
			"    site_word(R, L, w) = site_tensor_of(L, λy:(B → num → num). COND(y = w, R.one, R.zero))",
	},
})}

// SiteWordOn — the basis tensor of a format at a word is a tensor on J, where the format has finitely
// many labels at every site and only the empty label off the finite set J, and the word is a choice of
// its labels: its coefficients are one at the word and zero elsewhere, in the ring, and zero off the
// choices.
var SiteWordOn = siteWordOnThm{family.Add(registry.ProofEntry{
	Name:       "SiteWordOn",
	Key:        "prop_706de15df5f45675",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀L:(B → set(num → num)). ∀w:(B → num → num).",
		Hypotheses: []string{
			"finite(J)",
			"∀s:B. finite(L(s))",
			"∀s:B. s ∉ J ⇒ L(s) = {λk:num. 0}",
			"w ∈ indexed_functions(J, λs:B. λk:num. 0, L)",
		},
		Conclusion: "site_tensor_on(R, J, site_word(R, L, w))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		L *Arrow[B, Set[Fun[Nat, Nat]]],
		w *Arrow2[B, Nat, Nat],
		finiteSites, finiteLabels, outside, choice Fact,
	) {
		a.Show(
			"the word's labels are the format, and its coefficients are one at the word and zero elsewhere",
			Simp(Fwd(SiteTensorOnDef), Fwd(SiteWordDef), Fwd(SiteLabelsDef), Fwd(SiteCoeffDef)),
			By(
				Normalized,
				finiteSites,
				finiteLabels,
				outside,
				choice,
				comm_ring.OneIn.Read(R),
				comm_ring.ZeroIn.Read(R)))
	}),
})}

// LabelledWordOnSites — a choice of a label of a tensor on a set of sites at every site is a word of
// the tensor: off the sites the tensor's only label is the empty label.
var LabelledWordOnSites = labelledWordOnSitesThm{family.Add(registry.ProofEntry{
	Name: "LabelledWordOnSites",
	Key:  "prop_e86155fed9a372cd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"∀t:B. y(t) ∈ T.labels(t)",
		},
		Conclusion: "y ∈ «Words»(J, T.labels)",
		Abbrev: Abbrev{
			// The words on the sites J with labels L: a label of L(s) at every site s of J, the empty label off J.
			{Name: "Words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λs:B. λk:num. 0, L)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		onT, labelled Fact,
	) {
		a.Show(
			"the word reads a label at each active site and the empty label elsewhere",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(labelled, onT, At(OnOutside, R, J, T)))
	}),
})}

// WordLabelAtSite — a word of a tensor on a set of sites reads a label of the tensor at every site: at
// an active site by the choice it makes, and off the sites the word and the tensor's only label are
// both the empty label.
var WordLabelAtSite = wordLabelAtSiteThm{family.Add(registry.ProofEntry{
	Name: "WordLabelAtSite",
	Key:  "prop_af10c16570c1ae53",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀y:(B → num → num). ∀s:B.",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"y ∈ «Words»(J, T.labels)",
		},
		Conclusion: "y(s) ∈ T.labels(s)",
		Abbrev: Abbrev{
			// The words on the sites J with labels L: a label of L(s) at every site s of J, the empty label off J.
			{Name: "Words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λs:B. λk:num. 0, L)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		s *Expr[B],
		onT, word Fact,
	) {
		zero := a.TermAs[Fun2[B, Nat, Nat]]("λt:B. λk:num. 0")
		labels := a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels")
		a.Show(
			"at an active site the word chooses a label; off the sites both are the empty label",
			BySets(
				word,
				onT,
				OnOutside.At(R, J, T, s),
				indexed_functions.IndexedFunctionsCoordinate.At(J, zero, labels, s, y),
				indexed_functions.IndexedFunctionsInactive.At(J, zero, labels, s, y)))
	}),
})}
