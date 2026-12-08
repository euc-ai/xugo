// coboundary_values.go — where the coboundary of a cochain complex takes its
// values: a member of the term of degree n goes to the term of degree n + 1.

package cochain_complex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// CochainCoboundaryIn — the coboundary of a cochain complex maps the term of
// degree n into the term of degree n + 1: it is a homomorphism between the
// modules of the two degrees, and a homomorphism keeps the carriers.
var CochainCoboundaryIn = cochainCoboundaryInThm{family.Add(registry.ProofEntry{
	Name: "CochainCoboundaryIn",
	Key:  "prop_be255efc3bd34ced",
	Build: CochainComplex.Law(Statement{
		Binders:    "∀n:num. ∀u:B.",
		Hypotheses: []string{"u ∈ Q.terms(n)"},
		Conclusion: "Q.d(n)(u) ∈ Q.terms(n + 1)",
	}, func(a *Argument, complex CochainComplexFact[on.R], n *Expr[Nat], u *Expr[B], term Fact) {
		hom := a.Have(
			"the coboundary is linear between the modules of the two degrees",
			"module_homomorphism(R, complex_module(Q, n), complex_module(Q, n + 1), Q.d(n))",
			By(CochainCoboundaryHom.Read(complex).At(n)))
		a.Show(
			"a homomorphism keeps the carriers, and each degree's carrier is its term",
			By(term, chain_complex.ComplexModuleDef, module_homomorphism.HomIn.Read(hom)))
	}),
})}
