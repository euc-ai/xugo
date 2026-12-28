// explicit_taps.go — the sites where a tensor has explicit taps of a value are sites of its legs:
// finitely many, and in every set that holds the sites of the legs.

package site_tensor

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteExplicitTapsFinite — the sites of Z where T has explicit taps of g are finitely many: each is
// the site z(j) of one of the m legs, and the m legs have finitely many sites.
var SiteExplicitTapsFinite = siteExplicitTapsFiniteThm{family.Add(registry.ProofEntry{
	Name: "SiteExplicitTapsFinite",
	Key:  "prop_3b31b94812f222d2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀m:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → B). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(B).",
		Hypotheses: []string{"site_explicit_taps(R, m, T, z, g, Z)"},
		Conclusion: "finite(Z)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		m *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow[Nat, B],
		g *Arrow[Fun2[Nat, Nat, Nat], Nat],
		Z *Expr[Set[B]],
		taps Fact,
	) {
		legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
		sites := a.TermAs[Set[B]]("image(z, {j:num | j < m})")
		within := a.Have(
			"each point of Z is the site of one of the m legs",
			"Z ⊆ image(z, {j:num | j < m})",
			BySets(a.Simplified(taps, Fwd(SiteExplicitTapsDef))))
		a.Show(
			"so Z lies in the finite set of the sites of the m legs",
			By(
				within,
				num_segment.FiniteBelowStrict.At(m),
				finite_set.FiniteImage.At(z, legs),
				finite_set.FiniteSubset.At(Z, sites)))
	}),
})}

// SiteExplicitTapsWithin — the sites of Z where T has explicit taps of g lie in every set P that
// holds the sites of the m legs: each is the site of one of them.
var SiteExplicitTapsWithin = siteExplicitTapsWithinThm{family.Add(registry.ProofEntry{
	Name: "SiteExplicitTapsWithin",
	Key:  "prop_dba3cd8bc0f84f85",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀m:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → B). " +
			"∀g:((num → num → num) → num). " +
			"∀Z P:set(B).",
		Hypotheses: []string{
			"site_explicit_taps(R, m, T, z, g, Z)",
			"∀j:num. j < m ⇒ z(j) ∈ P",
		},
		Conclusion: "Z ⊆ P",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		m *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow[Nat, B],
		g *Arrow[Fun2[Nat, Nat, Nat], Nat],
		Z, P *Expr[Set[B]],
		taps, legsIn Fact,
	) {
		a.Show(
			"each point of Z is the site of one of the m legs, which P holds",
			BySets(a.Simplified(taps, Fwd(SiteExplicitTapsDef)), legsIn))
	}),
})}
