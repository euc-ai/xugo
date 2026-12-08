// structure_sheaf.go — over a subfield of an algebraically closed field, the
// fields of the étale site, restricted along the maps of morphisms, are a sheaf
// of sets: Galois descent holds.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldStructureSheaf — Over a subfield of an algebraically closed field, the fields of the étale site, each restricted along the map of a morphism, are a sheaf of sets: by Galois descent, the members of a Galois extension fixed by its group are the base.
var FieldStructureSheaf = fieldStructureSheafThm{family.Add(registry.ProofEntry{
	Name: "FieldStructureSheaf",
	Key:  "prop_97dfd28e2d6f24a2",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
		},
		Conclusion: "site_sheaf(field_etale_site(M, K), " +
			"    field_etale_coverage(M, K), " +
			"    λE:set(A). E, " +
			"    λf:morphism_triple(set(A), A → A). f.map)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		closed, subfield Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		presheaf := a.Have(
			"the fields with the maps of morphisms are a presheaf of sets",
			"site_presheaf(field_etale_site(M, K), λE:set(A). E, λf:morphism_triple(set(A), A → A). f.map)",
			Unfold(site.SitePresheafDef),
			SplitConjAll(
				Case(
					"the étale site of a field is a category",
					By(FieldEtaleCategory.Read(M).At(K))),
				Case(
					"the map of a morphism carries its target into its source",
					Derive(func(b *Argument) {
						b.Fix("f")
						s := b.FixAs[A]("s")
						morphism := b.Assume()
						hom := b.Have(
							"the map of a morphism is a ring homomorphism from its target to its source",
							"ring_homomorphism(restrict_ring(field_ring(M), f.target), "+
								"    restrict_ring(field_ring(M), f.source), "+
								"    f.map)",
							By(morphism))
						b.Show(
							"a ring homomorphism keeps its carriers",
							By(morphism, ring_homomorphism.MapIn.Read(hom).AsFact().At(s)))
					})),
				Case(
					"the map of an identity is the identity on the field",
					By(functions.NormalizeOnDef)),
				Case(
					"the map of a composite applies the second map first",
					By(functions.NormalizeOnDef, functions.ComposeApply))))
		descent := a.Have(
			"a member of a Galois extension that its group fixes lies in the base",
			Statement{
				Binders: "∀U V:set(A).",
				Hypotheses: []string{
					"U ∈ field_etale_site(M, K).objects",
					"V ∈ field_etale_site(M, K).objects",
					"U ⊆ V",
					"galois_over(M, U, V)",
				},
				Conclusion: "injective_on(U, field_etale_morphism(V, U, λx:A. x).map) ∧ " +
					"image(field_etale_morphism(V, U, λx:A. x).map, U) = " +
					"group_invariants(galois_group(M, U, V), " +
					"    V, " +
					"    λσ:permutation(A). field_etale_morphism(V, V, permutation_map(σ)).map)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				V := b.FixAs[Set[A]]("V")
				galois := b.Conjuncts(
					b.Assume(),
					"U is an object",
					"V is an object",
					"U lies in V",
					"V is Galois over U")
				subfields := b.Have(
					"both are subfields",
					"subfield(M, U) ∧ subfield(M, V)",
					By(galois[0], galois[1], FieldEtaleObjectIff.At(ops, K, U), FieldEtaleObjectIff.At(ops, K, V)))
				fixed := b.Have(
					"the members of V that its Galois group over U fixes are U",
					"fixed_field(V, field_automorphisms(M, U, V)) = U",
					By(
						subfields,
						galois[2],
						galois[3],
						set_order.SubsetRefl,
						galois_correspondence.CorrespondenceFixed.Read(M).At(U, U, V)))
				fixedPoints := b.Simplified(fixed, Fwd(field_automorphism.FixedFieldDef))
				b.Show(
					"the inclusion of U is injective, and its image is the invariants of the Galois group",
					Simp(Fwd(FieldEtaleMorphismDef)),
					SplitConjAll(
						Case(
							"the inclusion is injective",
							By(functions.InjectiveOnDef, functions.NormalizeOnDef)),
						Case(
							"its image is U, which is the fixed field",
							Simp(
								Fwd(group_module.GroupInvariantsDef),
								Fwd(field_automorphism.GaloisGroupDef),
								Fwd(group.RestrictGroupDef),
								Fwd(functions.NormalizeOnDef)),
							BySets(fixedPoints))))
			}))
		a.Show(
			"a presheaf with Galois descent is a sheaf",
			By(
				M,
				closed,
				subfield,
				presheaf,
				descent,
				FieldSheafGaloisDescent.Read(M).At(
					K,
					a.TermAs[Fun2[Set[A], A, Bool]]("λE:set(A). E"),
					a.TermAs[Fun2[MorphismTriple[Set[A], Fun[A, A]], A, A]](
						"λf:morphism_triple(set(A), A → A). f.map"))))
	}),
})}
