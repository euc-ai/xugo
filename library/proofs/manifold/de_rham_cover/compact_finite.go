// Compact smooth manifolds admit finite smooth good covers, whose Čech cohomology
// is finite-dimensional and isomorphic to de Rham cohomology via the sheaf theorem.

package de_rham_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_sheaf"
	"github.com/euc-ai/xugo/library/proofs/manifold/good_cover"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CompactManifoldFiniteCohomology — each de Rham cohomology group of a compact
// smooth manifold is finite-dimensional by comparison with a finite good cover.
var CompactManifoldFiniteCohomology = compactManifoldFiniteCohomologyThm{family.Add(registry.ProofEntry{
	Name: "CompactManifoldFiniteCohomology",
	Key:  "prop_21235cae5f5e04c1",
	Reading: "Compact smooth manifolds may be empty or disconnected and need no orientation. " +
		"Finiteness comes from a finite smooth good cover and the sheaf–Čech comparison.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀k:num.",
		Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)"},
		Conclusion: "finite_dimensional(real_ring, de_rham_cohomology_module(M, k))",
		Abbrev: Abbrev{
			{Name: "push", Text: "λx:A. λf:morphism_triple(set(A), bool). λu:bool. u"},
			{Name: "constantRestrict", Text: "λf:morphism_triple(set(A), bool). λs:(A → real). λx:A. " +
				"    COND(x ∈ f.source, s(x), regular_module(real_ring).zero)"},
			{Name: "realConstants", Text: "locally_constant_sheaf(M.topology, regular_module(real_ring))"},
			{Name: "cover cohomology", Text: "λ𝒮:set(set(A)). " +
				"    cohomology_module(site_cech_complex(real_ring, " +
				"            open_site(M.topology), " +
				"            «realConstants», " +
				"            «constantRestrict», " +
				"            open_inclusions(⋃M.topology, 𝒮)), " +
				"        k)"},
			{Name: "sheaf cohomology", Text: "sheaf_cohomology(real_ring, " +
				"    open_site(M.topology), " +
				"    ⋃M.topology, " +
				"    open_site_lifts, " +
				"    «push», " +
				"    «realConstants», " +
				"    «constantRestrict», " +
				"    ⋃M.topology, " +
				"    k)"},
		},
	},
		func(a *Argument, manifold Fact, k *Expr[Nat], compact Fact) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			topology := a.TermAs[Set[Set[A]]]("M.topology")
			whole := a.TermAs[Set[A]]("⋃M.topology")
			wholeCover := a.TermAs[Set[Set[A]]]("{⋃M.topology}")
			inv := a.TermAs[Fun[Real, Real]]("real_field_ops.inv")

			wholeOpen := a.Have(
				"the whole manifold is open",
				"⋃M.topology ∈ M.topology",
				By(smooth_manifold.SmoothManifoldTopology.Read(manifold), topological_space.SpaceOpen.At(topology)))
			coverOpen := a.Have(
				"the one-member cover consists of open sets",
				"{⋃M.topology} ⊆ M.topology",
				By(wholeOpen, set_order.SingSubset.At(topology, whole)))
			coverUnion := a.Have(
				"the one-member cover covers the manifold",
				"⋃M.topology ⊆ ⋃{⋃M.topology}",
				BySets())
			𝒮, goodFinite := a.ObtainAs[Set[Set[A]]](
				"compactness gives a finite smooth good cover of the whole manifold",
				"∃𝒮:set(set(A)). smooth_good_cover(M, ⋃M.topology, 𝒮) ∧ finite(𝒮)",
				Named("𝒮"),
				By(
					manifold,
					compact,
					wholeOpen,
					coverOpen,
					coverUnion,
					good_cover.CountableSmoothGoodCover.At(M, whole, wholeCover)))
			acyclic := a.Have(
				"the good cover is de Rham acyclic",
				"de_rham_acyclic_cover(M, ⋃M.topology, 𝒮)",
				By(manifold, goodFinite, de_rham_sheaf.GoodCoverDeRhamAcyclic.At(M, whole, 𝒮)))
			finiteCech := a.Have(
				"the Čech cohomology of the finite good cover is finite-dimensional",
				"finite_dimensional(real_ring, «cover cohomology»(𝒮))",
				By(manifold, goodFinite, de_rham_sheaf.GoodCoverCechFiniteDimensional.At(M, whole, 𝒮, k)))
			lerayIso := a.Have(
				"Leray's comparison identifies the Čech cohomology with the sheaf cohomology",
				"module_isomorphism(real_ring, "+
					"    «cover cohomology»(𝒮), "+
					"    «sheaf cohomology», "+
					"    leray_comparison(real_ring, "+
					"        open_site(M.topology), "+
					"        ⋃M.topology, "+
					"        open_site_lifts, "+
					"        «push», "+
					"        «realConstants», "+
					"        «constantRestrict», "+
					"        ⋃M.topology, "+
					"        open_inclusions(⋃M.topology, 𝒮), "+
					"        k))",
				By(manifold, acyclic, de_rham_sheaf.DeRhamAcyclicCoverLeray.At(M, whole, 𝒮)))
			realField := a.Have(
				"the real scalars form a field",
				"ring_subfield(real_ring, real_field_ops.inv, real_ring.carrier)",
				By(Normalized, field.FieldRingSubfield.Read(real_field.FieldOn), real_field.RealFieldRing))
			finiteSheaf := a.Have(
				"the sheaf cohomology is therefore finite-dimensional",
				"finite_dimensional(real_ring, «sheaf cohomology»)",
				By(realField, finiteCech, module_dimension.IsomorphismDim.Read(lerayIso).At(inv)))

			wholeManifold := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, ⋃M.topology)")
			sameDeRham := a.Have(
				"the de Rham complex on the whole open submanifold "+
					"is the manifold's own, giving the same cohomology",
				"«open cohomology»(⋃M.topology, k) = de_rham_cohomology_module(M, k)",
				By(
					Normalized,
					manifold,
					de_rham_sheaf.WholeDeRhamSheaf.At(M),
					de_rham_sheaf.DeRhamSheafDef.At(M, whole),
					de_rham.CohomologyModuleDef.At(M, k),
					de_rham.CohomologyModuleDef.At(wholeManifold, k)))
			deRhamIso := a.Have(
				"the de Rham comparison is an isomorphism onto the sheaf cohomology",
				"module_isomorphism(real_ring, "+
					"    de_rham_cohomology_module(M, k), "+
					"    «sheaf cohomology», "+
					"    de_rham_sheaf_comparison(M, ⋃M.topology, k))",
				By(manifold, wholeOpen, sameDeRham, de_rham_sheaf.DeRhamSheafTheorem.At(M, whole, k)))
			inverseIso := a.Have(
				"the inverse comparison is an isomorphism from sheaf cohomology to de Rham cohomology",
				"module_isomorphism(real_ring, "+
					"    «sheaf cohomology», "+
					"    de_rham_cohomology_module(M, k), "+
					"    inverse_on(de_rham_cohomology_module(M, k).carrier, "+
					"        de_rham_sheaf_comparison(M, ⋃M.topology, k)))",
				By(module_homomorphism.IsomorphismInverse.Read(deRhamIso)))
			a.Show(
				"the inverse comparison carries finite-dimensionality to de Rham cohomology",
				By(realField, finiteSheaf, module_dimension.IsomorphismDim.Read(inverseIso).At(inv)))
		}),
})}
