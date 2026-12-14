// subcomplex_sequences.go — the short exact sequences a subcomplex and a
// cochain map onto in each degree give: a subcomplex is a complex, included
// by a cochain map; the kernels of a cochain map onto in each degree, and a
// subcomplex with the quotient by it, are short exact sequences.

package cohomology_long_exact

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SubcomplexCochainComplex — a subcomplex N of a cochain complex Q, with the
// operations and coboundary of Q, is a cochain complex, and its inclusion into
// Q is a cochain map: in each degree its module is that of Q restricted to
// N(n), a module as N(n) is a submodule, the coboundary restricts to a linear
// map between them, and the inclusion is the identity restricted to N(n).
var SubcomplexCochainComplex = subcomplexCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "SubcomplexCochainComplex",
	Key:  "prop_5fbb28c51e9ececd",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀N:(num → set(B)).",
		Hypotheses: []string{"cochain_subcomplex(R, Q, N)"},
		Conclusion: "cochain_complex(R, subcomplex(Q, N)) ∧ " +
			"cochain_map(R, subcomplex(Q, N), Q, λn:num. λu:B. u)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[ComplexOps[A, B]],
		N *Arrow[Nat, Set[B]],
		subcomplex Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(subcomplex, cochain_complex.CochainSubcomplexDef),
			"Q is a cochain complex",
			"each N(n) is a submodule of the cochains of degree n",
			"the coboundary carries N(n) into N(n + 1)")
		complexQ, submodules, closed := parts[0], parts[1], parts[2]
		restricted := a.Have(
			"in each degree the module of the subcomplex is that of Q restricted to N(n)",
			"∀n:num. complex_module(subcomplex(Q, N), n) = restrict_module(complex_module(Q, n), N(n))",
			Simp(
				Fwd(cochain_complex.SubcomplexDef),
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.RestrictModuleDef)),
			Basic())
		within := a.Have(
			"each N(n) lies among the cochains of degree n",
			"∀n:num. N(n) ⊆ Q.terms(n)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Show(
					"a submodule lies in its module",
					By(submodules.At(n), submodule.SubmoduleSubset, chain_complex.ComplexModuleDef))
			}))
		a.Show(
			"the restricted degrees and coboundaries make a cochain complex, and the inclusion a cochain map",
			SplitConj(
				Case(
					"the subcomplex is a cochain complex",
					Simp(Fwd(cochain_complex.CochainComplex)),
					Simp(Fwd(restricted)),
					SplitConjAll(
						Case(
							"each degree is a module, a submodule of Q's",
							Derive(func(b *Argument) {
								n := b.FixAs[Nat]("n")
								b.Show(
									"a submodule of a module is a module",
									By(
										submodules.At(n),
										cochain_complex.CochainModules.Read(complexQ).At(n),
										submodule.SubmoduleModuleOn))
							})),
						Case(
							"the coboundary restricts to a linear map of the degrees",
							Derive(func(b *Argument) {
								n := b.FixAs[Nat]("n")
								b.Show(
									"Q's coboundary is linear and carries N(n) into N(n + 1)",
									By(
										submodules,
										closed,
										cochain_complex.CochainCoboundaryHom.Read(complexQ).At(n),
										module_homomorphism.HomRestrict))
							})),
						Case(
							"two coboundaries in a row vanish on N(n), which lies among Q's cochains",
							By(within, cochain_complex.CochainCoboundaryTwice.Read(complexQ), set_basic.SubsetDef)))),
				Case(
					"the inclusion is a cochain map",
					Unfold(cochain_complex.CochainMapDef),
					Simp(Fwd(restricted)),
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						b.Show(
							"in each degree it is the identity of Q's module restricted to N(n)",
							By(
								submodules.At(n),
								module_homomorphism.HomRestrictSource,
								module_homomorphism.HomIdentity.At(R, b.TermAs[ModuleOps[A, B]]("complex_module(Q, n)")),
								cochain_complex.CochainModules.Read(complexQ).At(n),
								functions.IdentityApply))
					}))))
	}),
})}

// KernelShortExact — the kernels of a cochain map p onto in each degree, with
// the operations and coboundary of its source, give a short exact sequence
// 0 → ker p → Q → Q′′ → 0: they form a subcomplex, as the coboundary of a
// cochain that p kills goes to the coboundary of zero, so a cochain complex
// included by a cochain map, and in each degree the inclusion is one-to-one
// with image the kernel of p.
var KernelShortExact = kernelShortExactThm{family.Add(registry.ProofEntry{
	Name: "KernelShortExact",
	Key:  "prop_4f6bae3f0fea4737",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀Q'':complex_ops(A, C). ∀p:(num → B → C).",
		Hypotheses: []string{
			"cochain_complex(R, Q)",
			"cochain_complex(R, Q'')",
			"cochain_map(R, Q, Q'', p)",
			"∀n:num. image(p(n), Q.terms(n)) = Q''.terms(n)",
		},
		Conclusion: "short_exact_cochain_complexes(R, «kernel», Q, Q'', λn:num. λu:B. u, p)",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "subcomplex(Q, λn:num. group_kernel(Q''.zero, Q.terms(n), p(n)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[ComplexOps[A, B]],
		Qʺ *Expr[ComplexOps[A, C]],
		p *Arrow2[Nat, B, C],
		complexQ, complexQʺ, cochainP, onto Fact,
	) {
		kernels := a.Have(
			"the kernels of p form a subcomplex of Q",
			"cochain_subcomplex(R, Q, λn:num. group_kernel(Q''.zero, Q.terms(n), p(n)))",
			Unfold(cochain_complex.CochainSubcomplexDef),
			SplitConjAll(
				Case(
					"Q is a cochain complex",
					By(complexQ)),
				Case(
					"the kernel of a linear map is a submodule",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						linear := b.Have(
							"p(n) is linear",
							"module_homomorphism(R, complex_module(Q, n), complex_module(Q'', n), p(n))",
							By(cochain_complex.CochainMapHom.Read(cochainP).At(n)))
						b.Show(
							"so its kernel is a submodule",
							By(module_homomorphism.KernelSubmodule.Read(linear)))
					})),
				Case(
					"the coboundary of a cochain p kills is one p kills: p(n + 1) takes it to the coboundary of zero",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						u := b.FixAs[B]("u")
						killed := b.Conjuncts(
							b.Simplified(b.Assume(), Fwd(group_homomorphism.InKernel)),
							"u is a cochain of degree n",
							"p kills u")
						coboundary := b.Have(
							"the coboundary of Q'' is linear",
							"module_homomorphism(R, complex_module(Q'', n), complex_module(Q'', n + 1), Q''.d(n))",
							By(cochain_complex.CochainCoboundaryHom.Read(complexQʺ).At(n)))
						b.Show(
							"its coboundary is a cochain of degree n + 1 going to the coboundary of zero, zero",
							Simp(Fwd(group_homomorphism.InKernel)),
							By(
								killed[1],
								cochain_complex.CochainCoboundaryIn.Read(complexQ).At(n, u),
								cochain_complex.CochainMapSquare.Read(cochainP).At(n, u),
								killed[0],
								module_homomorphism.HomZero.Read(coboundary),
								chain_complex.ComplexModuleDef))
					}))))
		included := a.Conjuncts(
			GroupPremises(
				kernels,
				At(
					SubcomplexCochainComplex,
					R,
					Q,
					a.TermAs[Fun2[Nat, B, Bool]]("λn:num. group_kernel(Q''.zero, Q.terms(n), p(n))"))),
			"the kernels are a cochain complex",
			"included in Q by a cochain map")
		exact := a.Have(
			"in each degree the inclusion is one-to-one with image the kernel of p, and p is onto",
			"exact_complexes(«kernel», Q, Q'', λn:num. λu:B. u, p)",
			Unfold(chain_complex.ExactComplexesDef),
			Unfold(module_homomorphism.ExactAtDef),
			By(onto, set_image.ImageIdentity, functions.InjectiveOnDef))
		a.Show(
			"three cochain complexes, two cochain maps, exact in every degree",
			By(ShortExactCochainComplexes, included[0], complexQ, complexQʺ, included[1], cochainP, exact))
	}),
})}

// SubcomplexShortExact — a subcomplex N of a cochain complex Q, with the
// quotient by it, gives a short exact sequence 0 → N → Q → Q/N → 0: taking
// classes is a cochain map onto the quotient whose kernel in each degree is
// N(n) (cochain_complex.QuotientCochainComplex), so this is KernelShortExact
// for it.
var SubcomplexShortExact = subcomplexShortExactThm{family.Add(registry.ProofEntry{
	Name: "SubcomplexShortExact",
	Key:  "prop_23151ea75965ef0d",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀N:(num → set(B)).",
		Hypotheses: []string{"cochain_subcomplex(R, Q, N)"},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    subcomplex(Q, N), " +
			"    Q, " +
			"    quotient_complex(Q, N), " +
			"    λn:num. λu:B. u, " +
			"    λn:num. quotient_complex_class(Q, N, n))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[ComplexOps[A, B]],
		N *Arrow[Nat, Set[B]],
		subcomplex Fact,
	) {
		complexQ := a.Conjuncts(
			a.Unfolded(subcomplex, cochain_complex.CochainSubcomplexDef),
			"Q is a cochain complex",
			"each N(n) is a submodule",
			"kept by the coboundary")[0]
		quotient := a.Conjuncts(
			GroupPremises(subcomplex, cochain_complex.QuotientCochainComplex.At[A, B, B](R, Q, N)),
			"the quotient is a cochain complex",
			"taking classes is a cochain map onto it",
			"every element of the quotient is a class",
			"taking classes kills exactly N",
			"a cochain map keeping N passes to the quotient")
		kernelIsN := a.Have(
			"the kernels of taking classes are the N(n)",
			"(λn:num. "+
				"    group_kernel(quotient_complex(Q, N).zero, Q.terms(n), quotient_complex_class(Q, N, n))) = "+
				"N",
			Funext(),
			By(quotient[3]))
		sequence := GroupPremises(
			complexQ,
			quotient[0],
			quotient[1],
			quotient[2],
			At(
				KernelShortExact,
				R,
				Q,
				a.TermAs[ComplexOps[A, Fun[Nat, Set[B]]]]("quotient_complex(Q, N)"),
				a.TermAs[Fun2[Nat, B, Fun[Nat, Set[B]]]]("λn:num. quotient_complex_class(Q, N, n)")))
		a.Show(
			"the kernels of taking classes, a cochain map onto the quotient, are N",
			By(a.Simplified(sequence, Fwd(kernelIsN))))
	}),
})}
