// Cohomology compared in degree zero and along short exact rows. In degree
// zero there are no coboundaries, so an isomorphism out of the 0-cocycles
// passes to the cohomology (CohomologyZeroInducedIsomorphism).

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// CohomologyZeroInducedIsomorphism — An isomorphism from the 0-cocycles of a complex onto a module induces an isomorphism from the cohomology in degree zero onto it, the map on a class being its value on the class's one cocycle.
var CohomologyZeroInducedIsomorphism = cohomologyZeroInducedIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CohomologyZeroInducedIsomorphism",
	Key:  "prop_73acaf55b9dd5f64",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀N:module_ops(A, C). ∀f:(B → C).",
		Hypotheses: []string{"module_isomorphism(R, «cocycles», N, f)"},
		Conclusion: "module_isomorphism(R, cohomology_module(Q, 0), N, induced_map(f))",
		Abbrev: Abbrev{
			{Name: "cocycles", Text: "restrict_module(complex_module(Q, 0), cocycles(Q, 0))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[ComplexOps[A, B]],
		N *Expr[ModuleOps[A, C]],
		f *Arrow[B, C],
		iso Fact,
	) {
		Z := a.TermAs[ModuleOps[A, B]]("«cocycles»")
		parts := a.Conjuncts(
			a.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef),
			"f is linear on the 0-cocycles",
			"f is one-to-one on the 0-cocycles",
			"f is onto N")
		kernel := a.Have(
			"f kills only zero",
			"group_kernel(N.zero, «cocycles».carrier, f) = {«cocycles».zero}",
			By(parts[0], parts[1], module_homomorphism.KernelTrivialIffInjective.At(R, Z, N, f)))
		zero := a.Have(
			"the module of 0-cocycles has the zero of the complex",
			"«cocycles».zero = Q.zero",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.RestrictModuleDef)),
			Basic())
		noBoundaries := a.Have(
			"the only coboundary of degree zero is zero",
			"coboundaries(Q, 0) = {Q.zero}",
			Simp(Fwd(CoboundariesDef)),
			Basic())
		a.Show(
			"the first isomorphism theorem on the 0-cocycles",
			Simp(Fwd(CohomologyModuleDef)),
			By(
				kernel,
				zero,
				noBoundaries,
				parts[0],
				parts[2],
				module_record.RestrictModuleCarrier.At(N),
				module_homomorphism.FirstIsomorphism.At(R, Z, N, f)))
	}),
})}
