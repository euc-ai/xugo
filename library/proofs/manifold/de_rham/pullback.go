// Smooth pullback is a contravariant cochain map on the de Rham complex.

package de_rham

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/registry"
)

// PullbackCochain — a smooth map from M to N induces a cochain map from
// the de Rham complex of N to that of M.
var PullbackCochain = pullbackCochainThm{family.Add(registry.ProofEntry{
	Name: "PullbackCochain",
	Key:  "prop_6660f6dfec007eb8",
	Reading: "The cochain map runs from the complex of N to the complex of M. " +
		"Smooth-map membership includes both manifold predicates, even for empty carriers.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{"smooth_manifold_map(M, N, f)"},
		Conclusion: "cochain_map(real_ring, " +
			"    de_rham_complex(N), " +
			"    de_rham_complex(M), " +
			"    λq:num. manifold_form_pullback(M, N, q, f))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		f *Arrow[A, B],
		smooth Fact,
	) {
		type chart = Prod[Set[B], Fun2[B, Nat, Real]]
		type form = Fun3[chart, Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
		readDegreeModule := Chain(
			Simp(
				Fwd(differential_form.FormModulePointwise),
				Fwd(ComplexDef),
				Fwd(module_record.ModuleOpsData.Ext),
				Fwd(chain_complex.ComplexModuleDef)),
			Basic())
		a.Show(
			"pullback is linear in each degree and commutes with the differential",
			Unfold(cochain_complex.CochainMapDef),
			SplitConjAll(
				Case(
					"pullback is linear from k-forms on N to k-forms on M",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						formsN := b.Have(
							"degree k of the complex of N is the module of k-forms on N",
							"complex_module(de_rham_complex(N), k) = manifold_form_module(N, k)",
							readDegreeModule)
						formsM := b.Have(
							"degree k of the complex of M is the module of k-forms on M",
							"complex_module(de_rham_complex(M), k) = manifold_form_module(M, k)",
							readDegreeModule)
						b.Show(
							"pullback is a homomorphism between the two degree modules",
							By(Normalized, formsM, formsN, smooth, differential_form.PullbackLinear.At(M, N, k, f)))
					})),
				Case(
					"pullback commutes with exterior differentiation of k-forms on N",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						ω := b.FixAs[form]("ω")
						inDegree := b.Assume()
						b.Show(
							"the differential square commutes on the degree-k carrier",
							By(inDegree, smooth, differential_form.PullbackExteriorDerivative.At(M, N, k, f, ω)))
					}))))
	}),
})}

// PullbackCocycle — pulling a k-cocycle of the target's de Rham complex
// back along a smooth map gives a k-cocycle of the source's: pullback is
// a cochain map between the two de Rham complexes, and a cochain map
// carries cocycles to cocycles.
var PullbackCocycle = pullbackCocycleThm{family.Add(registry.ProofEntry{
	Name: "PullbackCocycle",
	Key:  "prop_d69de023d7087b34",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀f:(A → B). " +
			"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"ω ∈ cocycles(de_rham_complex(N), k)",
		},
		Conclusion: "manifold_form_pullback(M, N, k, f, ω) ∈ cocycles(de_rham_complex(M), k)",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			N *Expr[smooth_manifold.ManifoldOps[B]],
			k *Expr[Nat],
			f *Arrow[A, B],
			ω *Expr[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			smooth, cocycle Fact,
		) {
			target := a.Have(
				"the target's de Rham complex is a cochain complex",
				"cochain_complex(real_ring, de_rham_complex(N))",
				By(smooth, smooth_manifold.SmoothMapDef, Complex))
			source := a.Have(
				"so is the source's",
				"cochain_complex(real_ring, de_rham_complex(M))",
				By(smooth, smooth_manifold.SmoothMapDef, Complex))
			pullback := a.Have(
				"pullback along f is a cochain map",
				"cochain_map(real_ring, "+
					"    de_rham_complex(N), "+
					"    de_rham_complex(M), "+
					"    λq:num. manifold_form_pullback(M, N, q, f))",
				By(smooth, PullbackCochain))
			a.Show(
				"a cochain map carries cocycles to cocycles",
				By(
					source,
					pullback,
					cocycle,
					cochain_complex.CochainMapCocycles.Read(target).At(
						a.TermAs[chain_complex.ComplexOps[
							Real,
							Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
						]]("de_rham_complex(M)"),
						a.TermAs[Fun2[
							Nat,
							Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
							Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
						]]("λq:num. manifold_form_pullback(M, N, q, f)"),
						k)))
		}),
})}
