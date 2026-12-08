// units_sheaf.go — the multiplicative group as a sheaf on the étale site of a
// field: over each object its nonzero elements, a module over the integers,
// restricted along the map of a morphism.

package field_etale_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldUnitsSheaf — the multiplicative groups of the objects of the site, read
// as modules over the integers and restricted along the maps of morphisms, are
// a sheaf of modules. The map of a morphism is a ring homomorphism between two
// fields, so a homomorphism of their unit groups (FieldHomomorphismUnits) and a
// linear map of the modules. The carriers, the nonzero elements, are a sheaf of
// sets by Galois descent (FieldSheafGaloisDescent): along an inclusion of L in
// a Galois extension L' restriction is the identity on L, and the nonzero
// elements of L' fixed by Gal(L'/L) are those of its fixed field, which is L
// (CorrespondenceFixed).
var FieldUnitsSheaf = fieldUnitsSheafThm{family.Add(registry.ProofEntry{
	Name: "FieldUnitsSheaf",
	Key:  "prop_32d5e06c61f9a754",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
		},
		Conclusion: "module_site_sheaf(int_ring, " +
			"    field_etale_site(M, K), " +
			"    field_etale_coverage(M, K), " +
			"    «units», " +
			"    λg:morphism_triple(set(A), A → A). g.map)",
		Abbrev: Abbrev{
			// The multiplicative group of an object, as a module over the integers.
			{Name: "units", Text: "λE:set(A). group_integer_module(field_units(restrict_field(M, E)))"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K *Expr[Set[A]], closed, base Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		ends := a.Have(
			"the two ends of a morphism are fields, and its map is a homomorphism of their unit groups",
			Statement{
				Binders:    "∀f:morphism_triple(set(A), A → A).",
				Hypotheses: []string{"f ∈ field_etale_site(M, K).morphisms"},
				Conclusion: "field_on(restrict_field(M, f.target)) ∧ " +
					"field_on(restrict_field(M, f.source)) ∧ " +
					"group_homomorphism(field_units(restrict_field(M, f.target)), " +
					"    field_units(restrict_field(M, f.source)), " +
					"    f.map)",
			},
			Derive(func(b *Argument) {
				b.FixAs[fieldEtaleArrow]("f")
				arrow := b.Assume()
				target := b.TermAs[Set[A]]("f.target")
				source := b.TermAs[Set[A]]("f.source")
				b.Show(
					"a ring homomorphism between two fields is one of their unit groups",
					BySets(
						M,
						arrow,
						field.SubfieldFieldOn.At(ambient, target),
						field.SubfieldFieldOn.At(ambient, source),
						field.RestrictFieldRing.At(ambient, target),
						field.RestrictFieldRing.At(ambient, source),
						At(
							ring_homomorphism.FieldHomomorphismUnits,
							b.TermAs[FieldOps[A]]("restrict_field(M, f.target)"),
							b.TermAs[FieldOps[A]]("restrict_field(M, f.source)"),
							b.TermAs[Fun[A, A]]("f.map"))))
			}))
		presheaf := a.Have(
			"the unit groups are a presheaf of modules over the integers",
			"module_site_presheaf(int_ring, "+
				"    field_etale_site(M, K), "+
				"    «units», "+
				"    λg:morphism_triple(set(A), A → A). g.map)",
			Unfold(site.ModuleSitePresheafDef),
			SplitConjAll(
				Case(
					"the integers are a commutative ring",
					By(int_real_lift.CommRingOn)),
				Case(
					"the nonzero elements are a presheaf of sets",
					Unfold(site.SitePresheafDef),
					SplitConjAll(
						Case(
							"the site is a category",
							By(field_etale_site.FieldEtaleCategory.Read(M))),
						Case(
							"the map of a morphism carries a nonzero element of its target to one of its source",
							Derive(func(b *Argument) {
								f := b.FixAs[fieldEtaleArrow]("f")
								s := b.FixAs[A]("s")
								given := b.Conjuncts(
									b.Assume(),
									"f is a morphism",
									"s is a nonzero element of its target")
								b.Show(
									"a homomorphism of the unit groups keeps units",
									BySets(
										given[0],
										given[1],
										ends.At(f),
										group_homomorphism.MapIn.At(
											b.TermAs[GroupOps[A]]("field_units(restrict_field(M, f.target))"),
											b.TermAs[GroupOps[A]]("field_units(restrict_field(M, f.source))"),
											b.TermAs[Fun[A, A]]("f.map"),
											s)))
							})),
						Case(
							"the map of an identity is the identity on its object",
							BySets(functions.NormalizeOnDef)),
						Case(
							"the map of a composite applies the map of the second morphism first",
							Derive(func(b *Argument) {
								b.FixAs[fieldEtaleArrow]("f")
								b.FixAs[fieldEtaleArrow]("g")
								s := b.FixAs[A]("s")
								composable := b.Assume()
								b.Show(
									"on the target of g the normalized composite is the composite",
									BySets(
										composable,
										functions.NormalizeOnIn.At(
											b.TermAs[Set[A]]("g.target"),
											b.TermAs[A]("junk"),
											b.TermAs[Fun[A, A]]("f.map ∘ g.map"),
											s),
										functions.ComposeApply))
							})))),
				Case(
					"over each object the unit group is a module over the integers",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						object := b.Assume()
						b.Show(
							"an abelian group is a module over the integers, an integer acting by the power",
							BySets(
								M,
								object,
								field.SubfieldFieldOn.At(ambient, U),
								At(field.FieldUnitsAbelianGroupOn, b.TermAs[FieldOps[A]]("restrict_field(M, U)")),
								At(tate_module.GroupIntegerModuleOn, b.TermAs[GroupOps[A]]("field_units(restrict_field(M, U))"))))
					})),
				Case(
					"the map of a morphism is linear over the integers",
					Derive(func(b *Argument) {
						f := b.FixAs[fieldEtaleArrow]("f")
						arrow := b.Assume()
						targetUnits := b.TermAs[GroupOps[A]]("field_units(restrict_field(M, f.target))")
						sourceUnits := b.TermAs[GroupOps[A]]("field_units(restrict_field(M, f.source))")
						b.Show(
							"a homomorphism of abelian groups is linear over the integers",
							By(
								arrow,
								ends.At(f),
								At(field.FieldUnitsAbelianGroupOn, b.TermAs[FieldOps[A]]("restrict_field(M, f.target)")),
								At(field.FieldUnitsAbelianGroupOn, b.TermAs[FieldOps[A]]("restrict_field(M, f.source)")),
								tate_module.GroupIntegerModuleHom.At(targetUnits, sourceUnits, b.TermAs[Fun[A, A]]("f.map"))))
					}))))
		descent := a.Have(
			"along a Galois extension L' of L the nonzero elements "+
				"of L are the invariants of Gal(L'/L) in those of L'",
			Statement{
				Binders: "∀L L':set(A).",
				Hypotheses: []string{
					"L ∈ field_etale_site(M, K).objects",
					"L' ∈ field_etale_site(M, K).objects",
					"L ⊆ L'",
					"galois_over(M, L, L')",
				},
				Conclusion: "injective_on(L ∖ {M.zero}, field_etale_morphism(L', L, λx:A. x).map) ∧ " +
					"image(field_etale_morphism(L', L, λx:A. x).map, L ∖ {M.zero}) = " +
					"group_invariants(galois_group(M, L, L'), " +
					"    L' ∖ {M.zero}, " +
					"    λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ)).map)",
			},
			Derive(func(b *Argument) {
				L := b.FixAs[Set[A]]("L")
				LPrime := b.FixAs[Set[A]]("L'")
				given := b.Conjuncts(
					b.Assume(),
					"L is an object",
					"so is L'",
					"L lies in L'",
					"L' is Galois over L")
				fixed := b.Have(
					"the elements of L' fixed by the automorphisms over L are those of L",
					"fixed_field(L', field_automorphisms(M, L, L')) = L",
					By(
						given[0],
						given[1],
						given[2],
						given[3],
						field_etale_site.FieldEtaleObjectIff.At(ambient, K, L),
						field_etale_site.FieldEtaleObjectIff.At(ambient, K, LPrime),
						set_order.SubsetRefl,
						galois_correspondence.CorrespondenceFixed.Read(M).At(L, L, LPrime)))
				acts := b.Have(
					"an automorphism over L acts on L' through its map",
					Statement{
						Binders:    "∀g:permutation(A). ∀x:A.",
						Hypotheses: []string{"g ∈ field_automorphisms(M, L, L')", "x ∈ L'"},
						Conclusion: "field_etale_morphism(L', L', permutation_map(g)).map(x) = permutation_map(g, x)",
					},
					Derive(func(c *Argument) {
						g := c.FixAs[Permutation[A]]("g")
						c.FixAs[A]("x")
						within := c.Assume()
						c.Show(
							"the morphism of an automorphism is the automorphism on L'",
							By(
								given[0],
								given[1],
								given[2],
								within,
								field_automorphism.GaloisGroupCarrier.At(ambient, L, LPrime),
								field_etale_site.GaloisCoverAutomorphismArrow.Read(M).At(K, L, LPrime, g)))
					}))
				invariants := b.Have(
					"the nonzero elements of L' fixed by Gal(L'/L) are the nonzero elements of L",
					"group_invariants(galois_group(M, L, L'), "+
						"    L' ∖ {M.zero}, "+
						"    λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ)).map) = "+
						"L ∖ {M.zero}",
					Unfold(group_module.GroupInvariantsDef),
					BySets(
						acts,
						fixed,
						given[2],
						field_automorphism.FixedFieldDef.At(
							LPrime, b.TermAs[Set[Permutation[A]]]("field_automorphisms(M, L, L')"))))
				b.Show(
					"restriction to L is the identity there, one-to-one with image the nonzero elements of L",
					BySets(
						invariants,
						given[0],
						given[1],
						given[2],
						functions.InjectiveOnDef,
						field_etale_site.FieldEtaleInclusionArrow.Read(M).At(K, L, LPrime)))
			}))
		a.Show(
			"the carriers are a sheaf of sets by Galois descent, so the units are a sheaf of modules",
			By(
				closed,
				base,
				presheaf,
				descent,
				site.ModuleSiteSheafDef,
				site.ModulePresheafSets.Read(presheaf),
				field_etale_site.FieldSheafGaloisDescent.Read(M).At(
					K,
					a.TermAs[Fun2[Set[A], A, Bool]]("λU:set(A). U ∖ {M.zero}"),
					a.TermAs[Fun2[fieldEtaleArrow, A, A]]("λg:morphism_triple(set(A), A → A). g.map"))))
	}),
})}
