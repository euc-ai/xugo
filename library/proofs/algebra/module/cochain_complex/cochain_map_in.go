package cochain_complex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// CochainMapIn — a cochain map carries each term of its source into the term
// of its target in the same degree: its component there is a homomorphism of
// the degree modules, whose carriers are the terms.
var CochainMapIn = cochainMapInThm{family.Add(registry.ProofEntry{
	Name: "CochainMapIn",
	Key:  "prop_78a9c6c662c3bd3",
	Build: CochainMapDef.Entry().Law(Statement{
		Binders: "∀n:num. ∀u:B.",
		Hypotheses: []string{
			"u ∈ Q.terms(n)",
		},
		Conclusion: "f(n)(u) ∈ Q'.terms(n)",
	},
		func(a *Argument, cochain Fact, n *Expr[Nat], u *Expr[B], term Fact) {
			linear := a.Have(
				"in degree n the map is a homomorphism of the degree modules",
				"module_homomorphism(R, complex_module(Q, n), complex_module(Q', n), f(n))",
				By(CochainMapHom.Read(cochain).At(n)))
			a.Show(
				"so u, an element of the degree module of Q, goes into the degree module of Q'",
				By(module_homomorphism.HomIn.Read(linear).At(a.MemberOf[on.Any](u, term))))
		}),
})}
