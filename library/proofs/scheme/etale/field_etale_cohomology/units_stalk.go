// units_stalk.go — the stalk of the units at the point of the field site:
// the value of a germ at the point identifies it with the units of the
// separable closure, as a Galois module.

package field_etale_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// unitsGerm is a representative of a germ of the units: an object, a lift
// of the point to it and a unit over it.
type unitsGerm = Prod[Set[A], Prod[Fun[A, A], A]]

// FieldUnitsStalk — the value of a germ of the units at the point of the
// site, x(s) at any representative (U, x, s), is an isomorphism of modules
// over the integers from the stalk onto the units of the separable closure
// of K, and moving the lifts of a germ by a permutation σ moves its value by
// σ. Every representative of the germ of s at x has the value x(s): a common
// refinement z of the two lifts sees both values as z at the equal
// restrictions. Two germs, or a germ and a multiple, are germs at one lift x
// (StalkCommonRepresentatives), and x is an embedding of its object into the
// separable closure, so a one-to-one linear map of the unit groups; and a
// unit u of the separable closure is the value of its germ at the inclusion
// of a finite Galois extension holding it (SeparableFiniteGalois).
var FieldUnitsStalk = fieldUnitsStalkThm{family.Add(registry.ProofEntry{
	Name: "FieldUnitsStalk",
	Key:  "prop_2bcec1dfac471dfe",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
		},
		Conclusion: "module_isomorphism(int_ring, " +
			"    «stalk», " +
			"    «units»(separable_closure(M, K)), " +
			"    «germValue») ∧ " +
			"(∀σ:permutation(A). ∀γ:set(prod(set(A), prod(A → A, A))). " +
			"    γ ∈ «stalk».carrier ⇒ " +
			"    «germValue»(site_stalk_action(field_etale_lift_action, σ, γ)) = " +
			"    permutation_map(σ, «germValue»(γ)))",
		Abbrev: Abbrev{
			// The multiplicative group of an object, as a module over the integers.
			{Name: "units", Text: "λE:set(A). group_integer_module(field_units(restrict_field(M, E)))"},
			// The germ of a unit at a lift of the point.
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λW:set(A). «units»(W).carrier, " +
				"    λg:morphism_triple(set(A), A → A). g.map)"},
			// The stalk of the units at the point of the site.
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    «units», " +
				"    λg:morphism_triple(set(A), A → A). g.map)"},
			// The value of a set of representatives: y(t) at one of its members (V, y, t).
			{Name: "germValue", Text: "λγ:set(prod(set(A), prod(A → A, A))). " +
				"εu:A. " +
				"∃V:set(A). " +
				"∃y:(A → A). " +
				"∃t:A. " +
				"    (V, y, t) ∈ γ ∧ y(t) = u"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K *Expr[Set[A]], closed, base Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		closure := a.TermAs[Set[A]]("separable_closure(M, K)")
		intRing := a.TermAs[RingOps[Int]]("int_ring")
		etale := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		lifts := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		units := a.TermAs[Fun[Set[A], ModuleOps[Int, A]]]("«units»")
		restriction := a.TermAs[Fun2[fieldEtaleArrow, A, A]]("λg:morphism_triple(set(A), A → A). g.map")
		closureUnits := a.TermAs[ModuleOps[Int, A]]("«units»(separable_closure(M, K))")
		stalk := a.TermAs[ModuleOps[Int, Set[unitsGerm]]]("«stalk»")
		presheaf := a.Have(
			"the units are a presheaf of modules over the integers",
			"module_site_presheaf(int_ring, "+
				"    field_etale_site(M, K), "+
				"    «units», "+
				"    λg:morphism_triple(set(A), A → A). g.map)",
			By(M, closed, base, site.ModuleSiteSheafDef, At(FieldUnitsSheaf, ambient, K)))
		point := a.Have(
			"the embeddings into M are a point of the site",
			"site_point(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    field_etale_lifts(M, K), "+
				"    field_etale_push)",
			By(closed, base, field_etale_site.FieldEtaleSitePointOn.Read(M).At(K)))
		filtering := a.Have(
			"so its lifts are a filtering copresheaf",
			"filtering_copresheaf(field_etale_site(M, K), field_etale_lifts(M, K), field_etale_push)",
			By(site_points.SitePointFiltering.Read(point)))
		pushValue := a.Have(
			"a pushed lift takes at s the value of the lift at the restriction of s",
			Statement{
				Binders:    "∀g:morphism_triple(set(A), A → A). ∀z:(A → A). ∀s:A.",
				Hypotheses: []string{"s ∈ g.target"},
				Conclusion: "field_etale_push(g, z, s) = z(g.map(s))",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[fieldEtaleArrow]("g")
				z := b.FixAs[Fun[A, A]]("z")
				s := b.FixAs[A]("s")
				inside := b.Assume()
				b.Show(
					"the push is the composite normalized off the target",
					By(
						inside,
						field_etale_site.FieldEtalePushDef.At(g, z),
						functions.NormalizeOnIn.At(
							b.TermAs[Set[A]]("g.target"),
							b.TermAs[A]("junk"),
							b.TermAs[Fun[A, A]]("z ∘ g.map"),
							s),
						functions.ComposeApply))
			}))
		representatives := a.Have(
			"every representative of the germ of s at x has the value x(s)",
			Statement{
				Binders:    "∀U:set(A). ∀x:(A → A). ∀s:A. ∀V:set(A). ∀y:(A → A). ∀t:A.",
				Hypotheses: []string{"s ∈ U ∖ {M.zero}", "(V, y, t) ∈ «germ»(U, x, s)"},
				Conclusion: "y(t) = x(s)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("U")
				b.FixAs[Fun[A, A]]("x")
				s := b.FixAs[A]("s")
				b.FixAs[Set[A]]("V")
				b.FixAs[Fun[A, A]]("y")
				t := b.FixAs[A]("t")
				given := b.Conjuncts(
					b.Assume(),
					"s is a unit of U",
					"(V, y, t) represents the germ")
				member := b.Conjuncts(
					b.Simplified(given[1], Fwd(site_points.InSiteGerm)),
					"V is an object",
					"y is a lift to V",
					"t is a unit of V",
					"the restrictions agree on a common refinement")
				g, h, z, span := b.Unpack3As[fieldEtaleArrow, fieldEtaleArrow, Fun[A, A]](member[3], "g", "h", "z")
				legs := b.Conjuncts(
					b.Unfolded(span, site_points.SitePointSpanDef),
					"g is a morphism",
					"so is h",
					"g and h share their source",
					"g ends at U",
					"h ends at V",
					"z is a lift to their source",
					"z pushed along g is x",
					"z pushed along h is y",
					"the restrictions agree")
				b.Show(
					"both values are z at the equal restrictions",
					BySets(
						given[0],
						member[2],
						legs[3],
						legs[4],
						legs[6],
						legs[7],
						legs[8],
						field_etale_site.FieldEtaleEndpoints.At(ambient, K, g),
						field_etale_site.FieldEtaleEndpoints.At(ambient, K, h),
						pushValue.At(g, z, s),
						pushValue.At(h, z, t)))
			}))
		reflexive := a.Have(
			"a unit at a lift represents its own germ, along the identity of its object",
			Statement{
				Binders: "∀U:set(A). ∀x:(A → A). ∀s:A.",
				Hypotheses: []string{
					"U ∈ field_etale_site(M, K).objects",
					"x ∈ field_etale_lifts(M, K, U)",
					"s ∈ U ∖ {M.zero}",
				},
				Conclusion: "(U, x, s) ∈ «germ»(U, x, s)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				x := b.FixAs[Fun[A, A]]("x")
				b.FixAs[A]("s")
				given := b.Assume()
				copresheaf := b.Conjuncts(
					b.Unfolded(field_etale_site.FieldEtaleCopresheaf.Read(M).At(K), site_points.SiteCopresheafDef),
					"the site is a category",
					"pushing keeps lifts",
					"the identity fixes each lift",
					"pushing along a composite pushes twice")
				span := b.Have(
					"the identity of U is a pointed common refinement of (U, x) with itself",
					"site_point_span(field_etale_site(M, K), "+
						"    field_etale_lifts(M, K), "+
						"    field_etale_push, "+
						"    U, "+
						"    x, "+
						"    U, "+
						"    x, "+
						"    field_etale_site(M, K).identity(U), "+
						"    field_etale_site(M, K).identity(U), "+
						"    x)",
					By(
						given,
						copresheaf[2].At(U, x),
						site_points.SitePointSpanDef,
						category.IdentityMorphism.Read(copresheaf[0]).AsFact().At(U)))
				b.Show(
					"the sections agree along the identity",
					By(given, span, site_points.InSiteGerm))
			}))
		chosen := a.Have(
			"a set of representatives that all have the value v, and has one, has the value v",
			Statement{
				Binders: "∀γ:set(prod(set(A), prod(A → A, A))). ∀v:A.",
				Hypotheses: []string{
					"∃V:set(A). ∃y:(A → A). ∃t:A. (V, y, t) ∈ γ",
					"∀V:set(A). ∀y:(A → A). ∀t:A. (V, y, t) ∈ γ ⇒ y(t) = v",
				},
				Conclusion: "«germValue»(γ) = v",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[unitsGerm]]("γ")
				b.FixAs[A]("v")
				given := b.Assume()
				b.Show(
					"the chosen value is that of a representative",
					By(HilbertDenoted, Broadcast, given))
			}))
		value := a.Have(
			"the value of the germ of s at x is x(s)",
			Statement{
				Binders: "∀U:set(A). ∀x:(A → A). ∀s:A.",
				Hypotheses: []string{
					"U ∈ field_etale_site(M, K).objects",
					"x ∈ field_etale_lifts(M, K, U)",
					"s ∈ U ∖ {M.zero}",
				},
				Conclusion: "«germValue»(«germ»(U, x, s)) = x(s)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				x := b.FixAs[Fun[A, A]]("x")
				s := b.FixAs[A]("s")
				given := b.Assume()
				b.Show(
					"the germ holds (U, x, s), and every representative has the value x(s)",
					By(
						given,
						reflexive.At(U, x, s),
						representatives.At(U, x, s),
						chosen.At(b.TermAs[Set[unitsGerm]]("«germ»(U, x, s)"), b.TermAs[A]("x(s)"))))
			}))
		closureSubfield := a.Have(
			"the separable closure of K is a subfield of M",
			"subfield(M, separable_closure(M, K))",
			By(closed, base, separable_closure.SeparableClosureSubfield.Read(M).At(K)))
		closureField := a.Have(
			"so its operations make it a field",
			"field_on(restrict_field(M, separable_closure(M, K)))",
			By(M, closureSubfield, field.SubfieldFieldOn.At(ambient, closure)))
		embedding := a.Have(
			"a lift is a one-to-one linear map of the units of its object into those of the separable closure",
			Statement{
				Binders: "∀U:set(A). ∀x:(A → A).",
				Hypotheses: []string{
					"U ∈ field_etale_site(M, K).objects",
					"x ∈ field_etale_lifts(M, K, U)",
				},
				Conclusion: "module_homomorphism(int_ring, «units»(U), «units»(separable_closure(M, K)), x) ∧ " +
					"injective_on(U, x)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				x := b.FixAs[Fun[A, A]]("x")
				given := b.Assume()
				image := b.TermAs[Set[A]]("image(x, U)")
				conjugates := b.Have(
					"the image of U is an object: a subfield of M separable over K",
					"subfield(M, image(x, U)) ∧ (∀u:A. u ∈ image(x, U) ⇒ separable_over(M, K, u))",
					By(
						given,
						base,
						field_etale_site.FieldEtaleImageObject.Read(M).At(K, U, x),
						field_etale_site.FieldEtaleObjectIff.At(ambient, K, image)))
				into := b.Have(
					"so x carries U into the separable closure",
					"∀u:A. u ∈ U ⇒ x(u) ∈ separable_closure(M, K)",
					BySets(
						conjugates,
						field.SubfieldSubset.At(ambient, image),
						separable_closure.SeparableClosureDef.At(ambient, K)))
				fields := b.Have(
					"x is a ring homomorphism from the field U to the field of the separable closure",
					"field_on(restrict_field(M, U)) ∧ "+
						"ring_homomorphism(field_ring(restrict_field(M, U)), "+
						"    field_ring(restrict_field(M, separable_closure(M, K))), "+
						"    x)",
					BySets(
						M,
						given,
						into,
						closureSubfield,
						field_etale_site.FieldEtaleObjectIff.At(ambient, K, U),
						field_etale_site.FieldEtaleLiftsDef.At(ambient, K, U),
						field.SubfieldFieldOn.At(ambient, U),
						field.SubfieldSubring.At(ambient, closure),
						field.RestrictFieldRing.At(ambient, U),
						field.RestrictFieldRing.At(ambient, closure),
						ring_homomorphism.RingHomCorestrict.At(
							b.TermAs[RingOps[A]]("restrict_ring(field_ring(M), U)"),
							b.TermAs[RingOps[A]]("field_ring(M)"),
							x,
							closure)))
				objectField := b.TermAs[FieldOps[A]]("restrict_field(M, U)")
				closureFieldOps := b.TermAs[FieldOps[A]]("restrict_field(M, separable_closure(M, K))")
				b.Show(
					"a homomorphism of fields is one-to-one and one of their unit groups, so linear over the integers",
					By(
						fields,
						closureField,
						At(ring_homomorphism.FieldHomomorphismUnits, objectField, closureFieldOps, x),
						At(ring_homomorphism.FieldHomomorphismInjective, objectField, closureFieldOps, x),
						At(field.FieldUnitsAbelianGroupOn, objectField),
						field.FieldUnitsAbelianGroupOn.Read(closureField),
						tate_module.GroupIntegerModuleHom.At(
							b.TermAs[GroupOps[A]]("field_units(restrict_field(M, U))"),
							b.TermAs[GroupOps[A]]("field_units(restrict_field(M, separable_closure(M, K)))"),
							x)))
			}))
		germs := a.Conjuncts(
			GroupPremises(
				filtering,
				presheaf,
				site_points.StalkModule.At[Int, Set[A], fieldEtaleArrow, Fun[A, A], A, A](
					intRing, etale, lifts, push, units, restriction)),
			"the germs form a module",
			"the germ map at a lift is linear",
			"two germs are equal exactly when the sections agree on a common refinement",
			"a map of presheaves gives a linear map of stalks")
		represented := a.Have(
			"every element of the stalk is the germ of a unit at a lift",
			Statement{
				Binders:    "∀γ:set(prod(set(A), prod(A → A, A))).",
				Hypotheses: []string{"γ ∈ «stalk».carrier"},
				Conclusion: "∃U:set(A). ∃x:(A → A). ∃s:A. " +
					"    γ = «germ»(U, x, s) ∧ " +
					"    U ∈ field_etale_site(M, K).objects ∧ " +
					"    x ∈ field_etale_lifts(M, K, U) ∧ " +
					"    s ∈ U ∖ {M.zero}",
			},
			By(At(site_points.InSiteStalk, etale, lifts, push, units, restriction)))
		maps := a.Have(
			"the value of a germ is a unit of the separable closure",
			Statement{
				Binders:    "∀γ:set(prod(set(A), prod(A → A, A))).",
				Hypotheses: []string{"γ ∈ «stalk».carrier"},
				Conclusion: "«germValue»(γ) ∈ separable_closure(M, K) ∖ {M.zero}",
			},
			Derive(func(b *Argument) {
				γ := b.FixAs[Set[unitsGerm]]("γ")
				inStalk := b.Assume()
				U, x, s, germOf := b.Unpack3As[Set[A], Fun[A, A], A](
					GroupPremises(inStalk, represented.At(γ)), "U", "x", "s")
				parts := b.Conjuncts(
					germOf,
					"γ is the germ of s at x",
					"U is an object",
					"x is a lift to U",
					"s is a unit of U")
				b.Show(
					"its value x(s) is the image of a unit under a linear map",
					By(
						parts[0],
						parts[1],
						parts[2],
						parts[3],
						value.At(U, x, s),
						embedding.At(U, x),
						module_homomorphism.HomIn.At(
							intRing, b.TermAs[ModuleOps[Int, A]]("«units»(U)"), closureUnits, x, s)))
			}))
		sums := a.Have(
			"the value of a sum of germs is the product of their values",
			Statement{
				Binders:    "∀γ δ:set(prod(set(A), prod(A → A, A))).",
				Hypotheses: []string{"γ ∈ «stalk».carrier", "δ ∈ «stalk».carrier"},
				Conclusion: "«germValue»(«stalk».add(γ, δ)) = M.mul(«germValue»(γ), «germValue»(δ))",
			},
			Derive(func(b *Argument) {
				γ := b.FixAs[Set[unitsGerm]]("γ")
				δ := b.FixAs[Set[unitsGerm]]("δ")
				both := b.Assume()
				U, x, s, t, _, common := b.Unpack5As[Set[A], Fun[A, A], A, A, A](
					GroupPremises(
						both,
						filtering,
						presheaf,
						site_points.StalkCommonRepresentatives.At(
							intRing, etale, lifts, push, units, restriction, γ, δ, γ)),
					"U",
					"x",
					"s",
					"t",
					"w")
				parts := b.Conjuncts(
					common,
					"U is an object",
					"x is a lift to U",
					"s is a unit of U",
					"t is a unit of U",
					"w is a unit of U",
					"γ is the germ of s",
					"δ is the germ of t",
					"γ is the germ of w")
				unitsU := b.TermAs[ModuleOps[Int, A]]("«units»(U)")
				germAt := b.TermAs[Fun[A, Set[unitsGerm]]]("«germ»(U, x)")
				unitsGroup := b.Have(
					"the units of U form a group under the product",
					"group_on(field_units(restrict_field(M, U)))",
					By(
						M,
						parts[0],
						field_etale_site.FieldEtaleObjectIff.At(ambient, K, U),
						field.SubfieldFieldOn.At(ambient, U),
						abelian_group.GroupOn,
						At(field.FieldUnitsAbelianGroupOn, b.TermAs[FieldOps[A]]("restrict_field(M, U)"))))
				product := b.Have(
					"so s · t is a unit of U",
					"M.mul(s, t) ∈ U ∖ {M.zero}",
					By(parts[2], parts[3], group.MulIn.Read(unitsGroup).AsFact().At(s, t)))
				b.Show(
					"the germ map and x are linear, and evaluation inverts the germ map",
					By(
						parts[0],
						parts[1],
						parts[2],
						parts[3],
						parts[5],
						parts[6],
						product,
						germs[1].At(U, x),
						value.At(U, x, s),
						value.At(U, x, t),
						value.At(U, x, b.TermAs[A]("M.mul(s, t)")),
						embedding.At(U, x),
						module_homomorphism.HomAdd.At(intRing, unitsU, stalk, germAt, s, t),
						module_homomorphism.HomAdd.At(intRing, unitsU, closureUnits, x, s, t)))
			}))
		multiples := a.Have(
			"the value of a multiple of a germ is the power of its value",
			Statement{
				Binders:    "∀c:int. ∀γ:set(prod(set(A), prod(A → A, A))).",
				Hypotheses: []string{"γ ∈ «stalk».carrier"},
				Conclusion: "«germValue»(«stalk».smul(c, γ)) = " +
					"«units»(separable_closure(M, K)).smul(c, «germValue»(γ))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Int]("c")
				γ := b.FixAs[Set[unitsGerm]]("γ")
				inStalk := b.Assume()
				integer := int_real_lift.IntegerRingCarrierUniversal.At(c)
				U, x, s, germOf := b.Unpack3As[Set[A], Fun[A, A], A](
					GroupPremises(inStalk, represented.At(γ)),
					"U",
					"x",
					"s")
				parts := b.Conjuncts(
					germOf,
					"γ is the germ of s at x",
					"U is an object",
					"x is a lift to U",
					"s is a unit of U")
				unitsU := b.TermAs[ModuleOps[Int, A]]("«units»(U)")
				germAt := b.TermAs[Fun[A, Set[unitsGerm]]]("«germ»(U, x)")
				power := b.Have(
					"c • s is a unit of U",
					"«units»(U).smul(c, s) ∈ U ∖ {M.zero}",
					By(
						integer,
						parts[1],
						parts[3],
						site.ModulePresheafModule.Read(presheaf).AsFact().At(U),
						module.SmulIn.At(intRing, unitsU, c, s)))
				b.Show(
					"the germ map and x are linear, and evaluation inverts the germ map",
					By(
						integer,
						parts[0],
						parts[1],
						parts[2],
						parts[3],
						power,
						germs[1].At(U, x),
						value.At(U, x, s),
						value.At(U, x, b.TermAs[A]("«units»(U).smul(c, s)")),
						embedding.At(U, x),
						module_homomorphism.HomSmul.At(intRing, unitsU, stalk, germAt, c, s),
						module_homomorphism.HomSmul.At(intRing, unitsU, closureUnits, x, c, s)))
			}))
		evaluationLinear := a.Have(
			"evaluation is linear over the integers",
			"module_homomorphism(int_ring, «stalk», «units»(separable_closure(M, K)), «germValue»)",
			By(
				germs[0],
				tate_module.GroupIntegerModuleOn.Read(field.FieldUnitsAbelianGroupOn.Read(closureField)),
				maps,
				sums,
				multiples,
				module_homomorphism.ModuleHomomorphismDef))
		oneToOne := a.Have(
			"two germs with one value are equal",
			Statement{
				Binders: "∀γ δ:set(prod(set(A), prod(A → A, A))).",
				Hypotheses: []string{
					"γ ∈ «stalk».carrier",
					"δ ∈ «stalk».carrier",
					"«germValue»(γ) = «germValue»(δ)",
				},
				Conclusion: "γ = δ",
			},
			Derive(func(b *Argument) {
				γ := b.FixAs[Set[unitsGerm]]("γ")
				δ := b.FixAs[Set[unitsGerm]]("δ")
				given := b.Conjuncts(
					b.Assume(),
					"γ lies in the stalk",
					"so does δ",
					"they have one value")
				U, x, s, t, _, common := b.Unpack5As[Set[A], Fun[A, A], A, A, A](
					GroupPremises(
						given[0],
						given[1],
						filtering,
						presheaf,
						site_points.StalkCommonRepresentatives.At(
							intRing, etale, lifts, push, units, restriction, γ, δ, γ)),
					"U",
					"x",
					"s",
					"t",
					"w")
				parts := b.Conjuncts(
					common,
					"U is an object",
					"x is a lift to U",
					"s is a unit of U",
					"t is a unit of U",
					"w is a unit of U",
					"γ is the germ of s",
					"δ is the germ of t",
					"γ is the germ of w")
				same := b.Have(
					"their values are x(s) and x(t), so x(s) = x(t)",
					"x(s) = x(t)",
					By(
						given[2],
						parts[0],
						parts[1],
						parts[2],
						parts[3],
						parts[5],
						parts[6],
						value.At(U, x, s),
						value.At(U, x, t)))
				equal := b.Have(
					"x is one-to-one on U, so s = t",
					"s = t",
					BySets(same, parts[0], parts[1], parts[2], parts[3], embedding.At(U, x), functions.InjectiveOnDef))
				b.Show(
					"so the germs agree",
					By(parts[5], parts[6], equal))
			}))
		onto := a.Have(
			"every unit u of the separable closure is the value "+
				"of its germ at a finite Galois level holding it",
			Statement{
				Binders:    "∀u:A.",
				Hypotheses: []string{"u ∈ separable_closure(M, K) ∖ {M.zero}"},
				Conclusion: "∃γ:set(prod(set(A), prod(A → A, A))). γ ∈ «stalk».carrier ∧ «germValue»(γ) = u",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				unit := b.Assume()
				single := b.TermAs[Set[A]]("{u}")
				finiteSubset := b.Have(
					"{u} is a finite subset of the separable closure",
					"finite({u}) ∧ {u} ⊆ separable_closure(M, K)",
					BySets(unit, finite_set.FiniteSing.At(u)))
				L, level := b.UnpackAs[Set[A]](
					GroupPremises(
						closed, base, finiteSubset, separable_closure.SeparableFiniteGalois.Read(M).At(K, single)),
					"L")
				parts := b.Conjuncts(
					level,
					"L is a subfield of M",
					"L contains K",
					"L contains u",
					"L is Galois over K",
					"L lies in the separable closure")
				object := b.Have(
					"L is an object of the site",
					"L ∈ field_etale_site(M, K).objects",
					BySets(
						parts[0],
						parts[1],
						parts[3],
						field_etale_site.FieldEtaleObjectIff.At(ambient, K, L),
						galois_correspondence.GaloisOverDef.At(ambient, K, L)))
				inclusion := b.TermAs[Fun[A, A]]("«inclusion of»(L)")
				germ := b.TermAs[Set[unitsGerm]]("«germ»(L, «inclusion of»(L), u)")
				lift := b.Have(
					"the inclusion of L is a lift of the point",
					"«inclusion of»(L) ∈ field_etale_lifts(M, K, L)",
					By(object, field_etale_site.FieldEtaleInclusionLift.Read(M).At(K, L)))
				inL := b.Have(
					"u is a unit of L",
					"u ∈ L ∧ u ∈ L ∖ {M.zero}",
					BySets(unit, parts[2]))
				b.Take(germ)
				b.Show(
					"its germ at the inclusion of L lies in the stalk, with the value u",
					By(
						object,
						lift,
						inL,
						value.At(L, inclusion, u),
						At(site_points.InSiteStalk, etale, lifts, push, units, restriction, germ),
						functions.NormalizeOnIn.At(L, b.TermAs[A]("junk"), b.TermAs[Fun[A, A]]("λa:A. a"), u)))
			}))
		moves := a.Have(
			"moving the lifts of a germ by σ moves its value by σ",
			Statement{
				Binders:    "∀σ:permutation(A). ∀γ:set(prod(set(A), prod(A → A, A))).",
				Hypotheses: []string{"γ ∈ «stalk».carrier"},
				Conclusion: "«germValue»(site_stalk_action(field_etale_lift_action, σ, γ)) = " +
					"permutation_map(σ, «germValue»(γ))",
			},
			Derive(func(b *Argument) {
				σ := b.FixAs[Permutation[A]]("σ")
				γ := b.FixAs[Set[unitsGerm]]("γ")
				inStalk := b.Assume()
				U, x, s, germOf := b.Unpack3As[Set[A], Fun[A, A], A](
					GroupPremises(inStalk, represented.At(γ)),
					"U",
					"x",
					"s")
				parts := b.Conjuncts(
					germOf,
					"γ is the germ of s at x",
					"U is an object",
					"x is a lift to U",
					"s is a unit of U")
				moved := b.TermAs[Set[unitsGerm]]("site_stalk_action(field_etale_lift_action, σ, γ)")
				move := b.TermAs[Fun[unitsGerm, unitsGerm]]("λw:prod(set(A), prod(A → A, A)). " +
					"    (fst(w), field_etale_lift_action(σ, fst(w), fst(snd(w))), snd(snd(w)))")
				values := b.Have(
					"every representative of the moved germ has the value σ(x(s))",
					Statement{
						Binders:    "∀V:set(A). ∀y:(A → A). ∀t:A.",
						Hypotheses: []string{"(V, y, t) ∈ site_stalk_action(field_etale_lift_action, σ, γ)"},
						Conclusion: "y(t) = permutation_map(σ, x(s))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Set[A]]("V")
						c.FixAs[Fun[A, A]]("y")
						c.FixAs[A]("t")
						member := c.Assume()
						_, found := c.UnpackAs[unitsGerm](
							c.Unfolded(c.Unfolded(member, site_points.SiteStalkActionDef), set_basic.ImageDef), "g")
						pieces := c.Conjuncts(
							found,
							"g represents γ",
							"(V, y, t) is g with its lift moved by σ")
						inGerm := c.Have(
							"g represents the germ of s at x",
							"g ∈ «germ»(U, x, s)",
							By(Normalized, pieces[0], parts[0]))
						W, z, r, triple := c.Unpack3As[Set[A], Fun[A, A], A](
							c.Unfolded(inGerm, site_points.SiteGermDef), "W", "z", "r")
						data := c.Conjuncts(
							triple,
							"W is an object",
							"z is a lift to W",
							"r is a unit of W",
							"the restrictions agree on a common refinement",
							"g is (W, z, r)")
						components := c.Simplified(
							pieces[1],
							Fwd(data[4]),
							Fwd(pairs.Fst),
							Fwd(pairs.Snd),
							Fwd(pairs.PairEq))
						represents := c.Have(
							"(W, z, r) represents the germ of s at x",
							"(W, z, r) ∈ «germ»(U, x, s)",
							By(inGerm, data[4]))
						c.Show(
							"y(t) is σ applied to z(r), which is x(s)",
							BySets(
								components,
								data[2],
								parts[3],
								represents,
								representatives.At(U, x, s, W, z, r),
								FieldEtaleLiftActionDef.At(σ, W, z),
								functions.NormalizeOnIn.At(
									W,
									c.TermAs[A]("junk"),
									c.TermAs[Fun[A, A]]("permutation_map(σ) ∘ z"),
									r),
								functions.ComposeApply))
					}))
				holds := b.Have(
					"(U, x, s) represents γ",
					"(U, x, s) ∈ γ",
					By(Normalized, parts[0], parts[1], parts[2], parts[3], reflexive.At(U, x, s)))
				inMoved := b.Simplified(
					GroupPremises(holds, set_image.FunInImage.At(move, γ, b.TermAs[unitsGerm]("(U, x, s)"))),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Rev(site_points.SiteStalkActionDef))
				b.Show(
					"a set of representatives all of value σ(x(s)) has that value",
					By(
						parts[0],
						parts[1],
						parts[2],
						parts[3],
						values,
						inMoved,
						value.At(U, x, s),
						chosen.At(moved, b.TermAs[A]("permutation_map(σ, x(s))"))))
			}))
		injective := a.Have(
			"so evaluation is one-to-one on the stalk",
			"injective_on(«stalk».carrier, «germValue»)",
			By(oneToOne, functions.InjectiveOnDef))
		within := a.Have(
			"the image of evaluation lies in the units of the separable closure",
			"image(«germValue», «stalk».carrier) ⊆ separable_closure(M, K) ∖ {M.zero}",
			By(maps, set_image.ImageSubsetIff))
		covers := a.Have(
			"and reaches each of them",
			"separable_closure(M, K) ∖ {M.zero} ⊆ image(«germValue», «stalk».carrier)",
			Unfold(set_basic.SubsetDef),
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				unit := b.Assume()
				γ, found := b.UnpackAs[Set[unitsGerm]](GroupPremises(unit, onto.At(u)), "γ")
				parts := b.Conjuncts(
					found,
					"γ lies in the stalk",
					"its value is u")
				b.Show(
					"u is the value of γ",
					By(
						parts[0],
						parts[1],
						set_image.FunInImage.At(
							b.TermAs[Fun[Set[unitsGerm], A]]("«germValue»"),
							b.TermAs[Set[Set[unitsGerm]]]("«stalk».carrier"),
							γ)))
			}))
		reached := a.Have(
			"so its image is the units of the separable closure",
			"image(«germValue», «stalk».carrier) = separable_closure(M, K) ∖ {M.zero}",
			By(within, covers, set_order.SubsetAntisym))
		a.Show(
			"evaluation is an isomorphism of the modules, and it moves with the lifts",
			By(evaluationLinear, injective, reached, module_homomorphism.ModuleIsomorphismDef, moves))
	}),
})}
