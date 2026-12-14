// Finite-dimensional singular homology, Betti numbers and Euler characteristics.

package de_rham_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_betti"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_cover"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_homology"
	"github.com/euc-ai/xugo/library/registry"
)

// SingularHomologyFinite — real singular homology of a compact smooth manifold
// is finite-dimensional in every degree.
var SingularHomologyFinite = singularHomologyFiniteThm{family.Add(registry.ProofEntry{
	Name: "SingularHomologyFinite",
	Key:  "prop_29ace6785beb13e0",
	Build: family.Theorem(
		Statement{
			Binders:    "∀M:smooth_manifold_on(A). ∀k:num.",
			Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)"},
			Conclusion: "finite_dimensional(real_ring, " +
				"    homology_module(singular_complex(real_ring, M.topology), k))",
			Abbrev: Abbrev{
				{Name: "cohomology", Text: "cohomology_module(singular_cochain_complex(M.topology), k)"},
				{Name: "homology", Text: "homology_module(singular_complex(real_ring, M.topology), k)"},
				{Name: "dual", Text: "hom_module(real_ring, «homology», regular_module(real_ring))"},
			},
		},
		func(a *Argument, smooth Fact, k *Expr[Nat], compact Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			inv := a.TermAs[Fun[Real, Real]]("real_field_ops.inv")

			realField := a.Have(
				"the real scalars form a field",
				"ring_subfield(real_ring, real_field_ops.inv, real_ring.carrier)",
				By(Normalized, field.FieldRingSubfield.Read(real_field.FieldOn), real_field.RealFieldRing))
			deRhamIso := a.Have(
				"the de Rham theorem identifies de Rham and real singular cohomology",
				"module_isomorphism(real_ring, "+
					"    de_rham_cohomology_module(M, k), "+
					"    «cohomology», "+
					"    de_rham_comparison(M, k))",
				By(smooth, DeRhamTheorem.At(M, k)))
			finiteCohomology := a.Have(
				"compactness makes de Rham cohomology finite-dimensional, hence so is singular cohomology",
				"finite_dimensional(real_ring, «cohomology»)",
				By(
					smooth,
					compact,
					realField,
					de_rham_cover.CompactManifoldFiniteCohomology.At(M, k),
					module_dimension.IsomorphismDim.Read(deRhamIso).At(inv)))
			dualIso := a.Have(
				"evaluation identifies singular cohomology with the full dual of singular homology",
				"module_isomorphism(real_ring, "+
					"    «cohomology», "+
					"    «dual», "+
					"    singular_cohomology_evaluation(singular_set(M.topology), k))",
				By(singular_cohomology.TopologicalUniversalCoefficient.At(T, k)))
			finiteDual := a.Have(
				"the full dual is finite-dimensional",
				"finite_dimensional(real_ring, «dual»)",
				By(realField, finiteCohomology, module_dimension.IsomorphismDim.Read(dualIso).At(inv)))
			chains := a.Have(
				"the real singular chains form a chain complex",
				"chain_complex(real_ring, singular_complex(real_ring, M.topology))",
				By(singular_homology.SingularChainComplex.Read(real_ring.CommRingOn).At(T)))
			homologyOn := a.Have(
				"singular homology is a real module",
				"module_on(real_ring, «homology»)",
				By(chain_complex.HomologyModuleOn.Read(chains).At(k)))
			a.Show(
				"a finite-dimensional full dual forces singular homology to be finite-dimensional",
				By(realField, finiteDual, module_dimension.DualFiniteDimensional.Read(homologyOn).At(inv)))
		}),
})}

// SingularHomologyAboveDimension — the degree-k real homology has only its
// zero class when k exceeds the manifold dimension.
var SingularHomologyAboveDimension = singularHomologyAboveDimensionThm{family.Add(registry.ProofEntry{
	Name: "SingularHomologyAboveDimension",
	Key:  "prop_8d25f66f6ac5f25c",
	Build: family.Theorem(
		Statement{
			Binders:    "∀M:smooth_manifold_on(A). ∀k:num.",
			Hypotheses: []string{"M.dim < k"},
			Conclusion: "homology_module(singular_complex(real_ring, M.topology), k).carrier = " +
				"{homology_module(singular_complex(real_ring, M.topology), k).zero}",
			Abbrev: Abbrev{
				{Name: "cohomology", Text: "cohomology_module(singular_cochain_complex(M.topology), k)"},
				{Name: "homology", Text: "homology_module(singular_complex(real_ring, M.topology), k)"},
				{Name: "dual", Text: "hom_module(real_ring, «homology», regular_module(real_ring))"},
			},
		},
		func(a *Argument, smooth Fact, k *Expr[Nat], above Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			inv := a.TermAs[Fun[Real, Real]]("real_field_ops.inv")

			singleton := a.Have(
				"de Rham cohomology above the manifold dimension consists only of zero",
				"de_rham_cohomology_module(M, k).carrier = {de_rham_cohomology_module(M, k).zero}",
				By(smooth, above, de_rham.CohomologyAboveDimension.At(M, k)))
			realField := a.Have(
				"the real scalars form a field",
				"ring_subfield(real_ring, real_field_ops.inv, real_ring.carrier)",
				By(Normalized, field.FieldRingSubfield.Read(real_field.FieldOn), real_field.RealFieldRing))
			forms := a.Have(
				"the forms on the manifold constitute a cochain complex",
				"cochain_complex(real_ring, de_rham_complex(M))",
				By(smooth, de_rham.Complex.At(M)))
			deRhamOn := a.Have(
				"its cohomology is a real module",
				"module_on(real_ring, de_rham_cohomology_module(M, k))",
				By(
					Normalized,
					de_rham.CohomologyModuleDef.At(M, k),
					cochain_complex.CohomologyModuleOn.Read(forms).At(k)))
			finiteCarrier := a.Have(
				"the singleton carrier is finite",
				"finite(de_rham_cohomology_module(M, k).carrier)",
				By(singleton, At(finite_set.FiniteSing, a.Term("de_rham_cohomology_module(M, k).zero"))))
			finiteDeRham := a.Have(
				"the finite carrier spans de Rham cohomology",
				"finite_dimensional(real_ring, de_rham_cohomology_module(M, k))",
				By(
					realField,
					finiteCarrier,
					module_dimension.FiniteCarrierFiniteDimensional.Read(deRhamOn).At(inv)))
			dimDeRham := a.Have(
				"the zero module has dimension zero",
				"module_dim(real_ring, de_rham_cohomology_module(M, k)) = 0",
				By(realField, finiteDeRham, singleton, module_dimension.DimZero.Read(deRhamOn).At(inv)))
			deRhamIso := a.Have(
				"the de Rham theorem identifies de Rham and real singular cohomology",
				"module_isomorphism(real_ring, "+
					"    de_rham_cohomology_module(M, k), "+
					"    «cohomology», "+
					"    de_rham_comparison(M, k))",
				By(smooth, DeRhamTheorem.At(M, k)))
			singularDim := a.Have(
				"the comparison carries finite-dimensionality and the dimension to singular cohomology",
				"finite_dimensional(real_ring, «cohomology») ∧ "+
					"module_dim(real_ring, «cohomology») = module_dim(real_ring, de_rham_cohomology_module(M, k))",
				By(realField, finiteDeRham, module_dimension.IsomorphismDim.Read(deRhamIso).At(inv)))
			dualIso := a.Have(
				"evaluation identifies singular cohomology with the full dual of singular homology",
				"module_isomorphism(real_ring, "+
					"    «cohomology», "+
					"    «dual», "+
					"    singular_cohomology_evaluation(singular_set(M.topology), k))",
				By(singular_cohomology.TopologicalUniversalCoefficient.At(T, k)))
			dualDim := a.Have(
				"the dual inherits the dimension of singular cohomology",
				"finite_dimensional(real_ring, «dual») ∧ "+
					"module_dim(real_ring, «dual») = module_dim(real_ring, «cohomology»)",
				By(realField, singularDim, module_dimension.IsomorphismDim.Read(dualIso).At(inv)))
			chains := a.Have(
				"the real singular chains form a chain complex",
				"chain_complex(real_ring, singular_complex(real_ring, M.topology))",
				By(singular_homology.SingularChainComplex.Read(real_ring.CommRingOn).At(T)))
			homologyOn := a.Have(
				"singular homology is a real module",
				"module_on(real_ring, «homology»)",
				By(chain_complex.HomologyModuleOn.Read(chains).At(k)))
			homologyDim := a.Have(
				"a finite-dimensional full dual forces its source to have the same finite dimension",
				"finite_dimensional(real_ring, «homology») ∧ "+
					"module_dim(real_ring, «homology») = module_dim(real_ring, «dual»)",
				By(realField, dualDim, module_dimension.DualFiniteDimensional.Read(homologyOn).At(inv)))
			a.Show(
				"singular homology has dimension zero, so its carrier is the singleton zero class",
				By(
					realField,
					homologyDim,
					dualDim,
					singularDim,
					dimDeRham,
					module_dimension.DimZero.Read(homologyOn).At(inv)))
		}),
})}

// BettiComparison — on a compact smooth manifold the de Rham Betti numbers
// agree degree by degree with the real singular Betti numbers.
var BettiComparison = bettiComparisonThm{family.Add(registry.ProofEntry{
	Name: "BettiComparison",
	Key:  "prop_c3d4f0ca0445c73e",
	Build: family.Theorem(
		Statement{
			Binders:    "∀M:smooth_manifold_on(A). ∀k:num.",
			Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)"},
			Conclusion: "de_rham_betti(M, k) = singular_betti(M.topology, k)",
			Abbrev: Abbrev{
				{Name: "cohomology", Text: "cohomology_module(singular_cochain_complex(M.topology), k)"},
				{Name: "homology", Text: "homology_module(singular_complex(real_ring, M.topology), k)"},
				{Name: "dual", Text: "hom_module(real_ring, «homology», regular_module(real_ring))"},
			},
		},
		func(a *Argument, smooth Fact, k *Expr[Nat], compact Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			inv := a.TermAs[Fun[Real, Real]]("real_field_ops.inv")

			realField := a.Have(
				"the real scalars form a field",
				"ring_subfield(real_ring, real_field_ops.inv, real_ring.carrier)",
				By(Normalized, field.FieldRingSubfield.Read(real_field.FieldOn), real_field.RealFieldRing))
			deRhamIso := a.Have(
				"the de Rham theorem identifies de Rham and real singular cohomology",
				"module_isomorphism(real_ring, "+
					"    de_rham_cohomology_module(M, k), "+
					"    «cohomology», "+
					"    de_rham_comparison(M, k))",
				By(smooth, DeRhamTheorem.At(M, k)))
			cohomologyDim := a.Have(
				"compactness gives finite-dimensional de Rham "+
					"cohomology, whose dimension passes to singular cohomology",
				"finite_dimensional(real_ring, «cohomology») ∧ "+
					"module_dim(real_ring, «cohomology») = module_dim(real_ring, de_rham_cohomology_module(M, k))",
				By(
					smooth,
					compact,
					realField,
					de_rham_cover.CompactManifoldFiniteCohomology.At(M, k),
					module_dimension.IsomorphismDim.Read(deRhamIso).At(inv)))
			dualIso := a.Have(
				"evaluation identifies singular cohomology with the full dual of singular homology",
				"module_isomorphism(real_ring, "+
					"    «cohomology», "+
					"    «dual», "+
					"    singular_cohomology_evaluation(singular_set(M.topology), k))",
				By(singular_cohomology.TopologicalUniversalCoefficient.At(T, k)))
			dualDim := a.Have(
				"the full dual has the dimension of singular cohomology",
				"module_dim(real_ring, «dual») = module_dim(real_ring, «cohomology»)",
				By(realField, cohomologyDim, module_dimension.IsomorphismDim.Read(dualIso).At(inv)))
			chains := a.Have(
				"the real singular chains form a chain complex",
				"chain_complex(real_ring, singular_complex(real_ring, M.topology))",
				By(singular_homology.SingularChainComplex.Read(real_ring.CommRingOn).At(T)))
			homologyOn := a.Have(
				"its homology is a real module",
				"module_on(real_ring, «homology»)",
				By(chain_complex.HomologyModuleOn.Read(chains).At(k)))
			homologyDim := a.Have(
				"finite-dimensional singular homology has the dimension of its full dual",
				"module_dim(real_ring, «dual») = module_dim(real_ring, «homology»)",
				By(
					smooth,
					compact,
					realField,
					SingularHomologyFinite.At(M, k),
					module_dimension.DualDim.Read(homologyOn).At(inv)))
			a.Show(
				"the Betti numbers are the equal dimensions of de Rham cohomology and singular homology",
				By(
					cohomologyDim,
					dualDim,
					homologyDim,
					de_rham_betti.BettiDef.At(M, k),
					singular_cohomology.BettiDef.At(T, k)))
		}),
})}

// EulerComparison — on a compact smooth manifold the de Rham Euler
// characteristic agrees with the real singular Euler characteristic.
var EulerComparison = eulerComparisonThm{family.Add(registry.ProofEntry{
	Name: "EulerComparison",
	Key:  "prop_c17b4085795ccb91",
	Build: family.Theorem(
		Statement{
			Binders:    "∀M:smooth_manifold_on(A).",
			Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)"},
			Conclusion: "de_rham_euler(M) = singular_euler(M.topology, M.dim)",
		},
		func(a *Argument, smooth, compact Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			dim := a.TermAs[Nat]("M.dim")

			summands := a.Have(
				"Betti comparison gives the same signed contribution in each degree",
				"∀q:num. (-&1) ^ q * &de_rham_betti(M, q) = (-&1) ^ q * &singular_betti(M.topology, q)",
				Derive(func(b *Argument) {
					q := b.FixAs[Nat]("q")
					b.Do(By(Normalized, smooth, compact, BettiComparison.At(M, q)))
				}))
			a.Show(
				"both definitions sum these contributions through the manifold dimension",
				By(
					summands,
					de_rham_betti.EulerDef.At(M),
					singular_cohomology.EulerDef.At(T, dim),
					real_sum.CongruenceEverywhere.Inst[Nat]()))
		}),
})}
