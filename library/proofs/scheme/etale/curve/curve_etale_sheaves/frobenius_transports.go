// frobenius_transports.go — an extension of the geometric Frobenius to the
// separable closure carries the sheaves of the étale site of the geometric
// curve to themselves: the units, the roots of unity, the rational units and
// the divisors, each by a transport of sites.

package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_automorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// frobeniusSite gathers what an extension p of the geometric Frobenius does on
// the étale site: p is an automorphism of the separable closure, a subfield
// and a field; the transport it induces is an automorphism of the site and
// an isomorphism of sites (ReadFrobeniusActs); and it commutes with the maps
// of functions of morphisms (FrobeniusPullbackNatural).
type frobeniusSite struct {
	automorphism, separable, separableField, site, natural, sites Fact
	acts                                                          []Fact
}

func readFrobeniusSite(
	a *Argument,
	x Fact,
	p *Expr[symmetric_group.Permutation[A]],
	extends Fact,
) frobeniusSite {
	curveX := smooth_curve.ReadGeometricCurve(a, x)
	M, K, k, A0, A1, A01, t :=
		curveX.Ambient,
		curveX.Functions,
		curveX.Constants,
		curveX.Chart0,
		curveX.Chart1,
		curveX.Overlap,
		curveX.Coordinate
	closed := curveX.Closed
	sub := curveX.Subfield
	curve := curveX.Smooth
	automorphism, acts, sites := ReadFrobeniusActs(a, x, p, extends)
	separable := a.Have(
		"the separable closure of the geometric function field is a subfield",
		"subfield(X.ambient, separable_closure(X.ambient, «geometricField»))",
		By(
			closed,
			sub,
			curve,
			geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
			separable_closure.SeparableClosureSubfield.Read(M).At(a.TermAs[Set[A]]("«geometricField»"))))
	separableField := a.Have(
		"so it is a field",
		"field_on(«separableField»)",
		By(
			separable,
			field.SubfieldFieldOn.Read(M).At(
				a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)"))))
	site := a.Have(
		"the site is a coverage",
		"coverage(«etaleSite», «etaleCovers»)",
		By(curve_etale_site.CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
	natural := a.Have(
		"the transport commutes with the maps of functions",
		Statement{
			Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀s:A.",
			Hypotheses: []string{"f ∈ «etaleSite».morphisms"},
			Conclusion: "permutation_map(p, f.map(s)) = " +
				"curve_etale_automorphism(«separableField», p).map(f).map(permutation_map(p, s))",
		},
		By(extends, At(Read(FrobeniusPullbackNatural, x), p)))
	return frobeniusSite{
		automorphism:   automorphism,
		separable:      separable,
		separableField: separableField,
		site:           site,
		natural:        natural,
		sites:          sites,
		acts:           acts,
	}
}

// FrobeniusUnitsTransport — an extension p of the geometric Frobenius to the
// separable closure transports the units of the étale site of the geometric
// curve to themselves, a section going to its image under p: on each object p
// carries the units of its ring of functions onto the units of the image's
// (IsomorphismUnitsImage), isomorphically
// (FieldAutomorphismUnitsIsomorphism), and it commutes with the maps of
// functions (FrobeniusPullbackNatural).
var FrobeniusUnitsTransport = frobeniusUnitsTransportThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusUnitsTransport",
	Key:  "prop_1c5e92ae2416d300",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"«frobeniusExtends»(p)",
		},
		Conclusion: "site_transport(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_units(«separableField»), " +
			"    «pullback», " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_units(«separableField»), " +
			"    «pullback», " +
			"    «transport»(p), " +
			"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
	}, func(
		a *Argument,
		x Fact,
		p *Expr[symmetric_group.Permutation[A]],
		extends Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M := curveX.Ambient
		frob := readFrobeniusSite(a, x, p, extends)
		separable := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
		pMap := a.TermAs[Fun[A, A]]("permutation_map(p)")
		sheaf := a.Conjuncts(
			GroupPremises(MultiplicativeSheaves.Read(x).At(a.TermAs[Nat]("0"))),
			"the units are a sheaf",
			"the roots of unity are a sheaf",
			"the rational units are a sheaf",
			"the divisors are a sheaf")[0]
		presheaf := a.Unfolded(a.Unfolded(sheaf, site.ModuleSiteSheafDef), site.ModuleSitePresheafDef)
		oneToOne := a.Have(
			"p is one-to-one",
			"injective_on(𝕌, permutation_map(p))",
			By(symmetric_group.MapBijective.At(p)))
		isomorphisms := a.Have(
			"at each object p is an isomorphism of the units onto the units of the image",
			Statement{
				Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"U ∈ «etaleSite».objects"},
				Conclusion: "module_isomorphism(int_ring, " +
					"    etale_units(«separableField», U), " +
					"    etale_units(«separableField», «transport»(p).obj(U)), " +
					"    permutation_map(p))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				object := b.Assume()
				image := b.Have(
					"its image is an object",
					"«transport»(p).obj(U) ∈ «etaleSite».objects",
					BySets(
						frob.acts[2],
						GroupPremises(
							object,
							set_image.FunInImage.At(
								b.TermAs[Fun[siteObject, siteObject]]("«transport»(p).obj"),
								b.TermAs[Set[siteObject]]("«etaleSite».objects"),
								U))))
				rings := b.Have(
					"its functions lie in the separable closure",
					"fst(U) ∩ fst(snd(U)) ⊆ separable_closure(X.ambient, «geometricField»)",
					BySets(GroupPremises(object, curve_etale_objects.EtaleObjectRingsInField.Read(x).At(U))))
				common := b.Have(
					"the functions of the image are the images of the functions",
					"fst(«transport»(p).obj(U)) ∩ fst(snd(«transport»(p).obj(U))) = "+
						"image(permutation_map(p), fst(U) ∩ fst(snd(U)))",
					Simp(
						Fwd(curve_etale_automorphism.CurveEtaleAutomorphismDef),
						Fwd(curve_etale_automorphism.EtaleChartImageDef),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd)),
					By(
						oneToOne,
						set_image.ImageInterInj.At(pMap, b.TermAs[Set[A]]("fst(U)"), b.TermAs[Set[A]]("fst(snd(U))"))))
				sepField := b.TermAs[FieldOps[A]]("«separableField»")
				sepRing := b.TermAs[module_record.RingOps[A]]("field_ring(«separableField»)")
				regularSet := b.TermAs[Set[A]]("fst(U) ∩ fst(snd(U))")
				regular := b.Have(
					"its functions are a subring of the separable closure",
					"subring(field_ring(«separableField»), fst(U) ∩ fst(snd(U)))",
					By(
						object,
						frob.separableField,
						curve_etale_objects.EtaleCategoryObjectIff.At(
							sepField,
							b.TermAs[A]("X.coordinate"),
							b.TermAs[Set[A]]("«geometricChart0»"),
							b.TermAs[Set[A]]("«geometricChart1»"),
							U),
						curve_etale_objects.ChartRegularRing.At(
							sepField,
							b.TermAs[A]("X.coordinate"),
							b.TermAs[Set[A]]("«geometricChart0»"),
							b.TermAs[Set[A]]("«geometricChart1»"),
							U)))
				restricted := b.Have(
					"restricted to them, p is a ring isomorphism onto their image",
					"ring_isomorphism(restrict_ring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))), "+
						"    restrict_ring(field_ring(«separableField»), "+
						"        image(permutation_map(p), fst(U) ∩ fst(snd(U)))), "+
						"    permutation_map(p))",
					By(
						frob.separable,
						frob.automorphism,
						regular,
						field_automorphism.AutomorphismRingIsomorphism.Read(M).At(b.TermAs[Set[A]]("∅"), separable, p),
						ring_homomorphism.IsomorphismRestrict.At(sepRing, sepRing, pMap, regularSet)))
				units := b.Have(
					"p carries the units of U onto the units of its image",
					"image(permutation_map(p), "+
						"    {u:A | ring_unit(restrict_ring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))), u)}) = "+
						"{u:A | "+
						"    ring_unit(restrict_ring(field_ring(«separableField»), "+
						"            fst(«transport»(p).obj(U)) ∩ fst(snd(«transport»(p).obj(U)))), "+
						"        u)}",
					By(
						common,
						restricted,
						ring_homomorphism.IsomorphismUnitsImage.At(b.TermAs[module_record.RingOps[A]](
							"restrict_ring(field_ring(«separableField»), "+
								"    fst(U) ∩ fst(snd(U)))"), b.TermAs[module_record.RingOps[A]](
							"restrict_ring(field_ring(«separableField»), image(permutation_map(p), fst(U) ∩ fst(snd(U))))"),
							pMap)))
				nonzeroPoints := b.Have(
					"they are nonzero members of the separable closure",
					Statement{
						Binders: "∀u:A.",
						Hypotheses: []string{
							"ring_unit(restrict_ring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))), u)",
						},
						Conclusion: "u ∈ separable_closure(X.ambient, «geometricField») ∖ {X.ambient.zero}",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[A]("u")
						unit := c.Assume()
						_, inverse := c.ObtainAs[A](
							"u has an inverse y among the functions on U",
							"∃y:A. y ∈ fst(U) ∩ fst(snd(U)) ∧ u ∈ fst(U) ∩ fst(snd(U)) ∧ u * y = X.ambient.one",
							By(c.Simplified(
								unit,
								Fwd(ring_ideal.RingUnitDef),
								Fwd(module_record.RestrictRingDef),
								Fwd(field.FieldRingDef),
								Fwd(field.RestrictFieldDef))))
						inSeparable := c.Have(
							"both lie in the separable closure",
							"u ∈ separable_closure(X.ambient, «geometricField») ∧ "+
								"y ∈ separable_closure(X.ambient, «geometricField»)",
							BySets(rings, inverse))
						inField := c.Have(
							"so u is a unit of the separable closure",
							"ring_unit(field_ring(«separableField»), u)",
							Simp(Fwd(ring_ideal.RingUnitDef), Fwd(field.FieldRingDef), Fwd(field.RestrictFieldDef)),
							By(inSeparable, inverse))
						c.Show(
							"and so a nonzero member of it",
							By(
								inField,
								field.UnitIffNonzeroOn.Read(frob.separableField).AsFact().At(u),
								field.RestrictFieldDef,
								set_basic.InDiff,
								set_basic.InSing))
					}))
				nonzero := b.Have(
					"the units of U are nonzero members of the separable closure",
					"{u:A | ring_unit(restrict_ring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))), u)} ⊆ "+
						"separable_closure(X.ambient, «geometricField») ∖ {X.ambient.zero}",
					BySets(nonzeroPoints))
				b.Show(
					"p is an automorphism of the separable closure carrying the units of U onto those of its image",
					By(
						frob.separable,
						frob.automorphism,
						nonzero,
						units,
						presheaf,
						object,
						image,
						EtaleUnitsDef,
						tate_module.FieldAutomorphismUnitsIsomorphism.Read(M).At(separable, p, b.TermAs[Set[A]](
							"{u:A | "+
								"    ring_unit(restrict_ring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))), "+
								"        u)}"), b.TermAs[Set[A]](
							"{u:A | "+
								"    ring_unit(restrict_ring(field_ring(«separableField»), "+
								"            fst(«transport»(p).obj(U)) ∩ fst(snd(«transport»(p).obj(U)))), "+
								"        u)}"))))
			}))
		a.Show(
			"the transport is an automorphism of the site, carrying "+
				"the units to the units and commuting with restriction",
			By(
				frob.sites,
				isomorphisms,
				frob.natural,
				At(
					site_isomorphism.SiteTransportDef,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«transport»(p)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"))))
	}),
})}

// FrobeniusRationalUnitsTransport — an extension p of the geometric
// Frobenius to the separable closure transports the rational units of the
// étale site of the geometric curve to themselves, a section going to its
// image under p: p carries the function field of each object onto the
// function field of its image (ChartAutomorphismActs), its nonzero members
// isomorphically (FieldAutomorphismUnitsIsomorphism), and it commutes with
// the maps of functions (FrobeniusPullbackNatural).
var FrobeniusRationalUnitsTransport = frobeniusRationalUnitsTransportThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusRationalUnitsTransport",
	Key:  "prop_aab8a691492f4513",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"«frobeniusExtends»(p)",
		},
		Conclusion: "site_transport(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_rational_units(«separableField»), " +
			"    «pullback», " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_rational_units(«separableField»), " +
			"    «pullback», " +
			"    «transport»(p), " +
			"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
	}, func(
		a *Argument,
		x Fact,
		p *Expr[symmetric_group.Permutation[A]],
		extends Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M := curveX.Ambient
		frob := readFrobeniusSite(a, x, p, extends)
		separable := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
		sheaf := a.Conjuncts(
			GroupPremises(MultiplicativeSheaves.Read(x).At(a.TermAs[Nat]("0"))),
			"the units are a sheaf",
			"the roots of unity are a sheaf",
			"the rational units are a sheaf",
			"the divisors are a sheaf")[2]
		presheaf := a.Unfolded(a.Unfolded(sheaf, site.ModuleSiteSheafDef), site.ModuleSitePresheafDef)
		zero := a.Have(
			"p fixes zero, the zero of the separable closure",
			"permutation_map(p, X.ambient.zero) = X.ambient.zero ∧ «separableField».zero = X.ambient.zero",
			By(
				frob.separable,
				frob.automorphism,
				field.RestrictFieldDef,
				field_automorphism.AutomorphismFixesUnits.Read(M).At(a.TermAs[Set[A]]("∅"), separable, p)))
		oneToOne := a.Have(
			"p is one-to-one",
			"∀x y:A. permutation_map(p, x) = permutation_map(p, y) ⇒ x = y",
			By(
				symmetric_group.MapBijective.At(p),
				set_basic.InUniv,
				functions.InjectiveOnDef.At(a.TermAs[Set[A]]("𝕌"), a.TermAs[Fun[A, A]]("permutation_map(p)"))))
		isomorphisms := a.Have(
			"at each object p is an isomorphism of the rational units onto the rational units of the image",
			Statement{
				Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"U ∈ «etaleSite».objects"},
				Conclusion: "module_isomorphism(int_ring, " +
					"    etale_rational_units(«separableField», U), " +
					"    etale_rational_units(«separableField», «transport»(p).obj(U)), " +
					"    permutation_map(p))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				object := b.Assume()
				image := b.Have(
					"its image is an object",
					"«transport»(p).obj(U) ∈ «etaleSite».objects",
					BySets(
						frob.acts[2],
						GroupPremises(
							object,
							set_image.FunInImage.At(
								b.TermAs[Fun[siteObject, siteObject]]("«transport»(p).obj"),
								b.TermAs[Set[siteObject]]("«etaleSite».objects"),
								U))))
				functionField := b.Have(
					"the function field of the image is the image of the function field, inside the separable closure",
					"etale_chart_field(«separableField», «transport»(p).obj(U)) = "+
						"image(permutation_map(p), etale_chart_field(«separableField», U)) ∧ "+
						"etale_chart_field(«separableField», U) ⊆ separable_closure(X.ambient, «geometricField»)",
					By(
						object,
						frob.acts[7],
						GroupPremises(object, curve_etale_objects.EtaleObjectRingsInField.Read(x).At(U))))
				nonzero := b.Have(
					"p carries the nonzero functions on U onto the nonzero "+
						"functions on its image, nonzero members of the separable closure",
					"image(permutation_map(p), etale_chart_field(«separableField», U) ∖ {«separableField».zero}) = "+
						"etale_chart_field(«separableField», «transport»(p).obj(U)) ∖ {«separableField».zero} ∧ "+
						"etale_chart_field(«separableField», U) ∖ {«separableField».zero} ⊆ "+
						"separable_closure(X.ambient, «geometricField») ∖ {X.ambient.zero}",
					BySets(functionField, zero, oneToOne))
				b.Show(
					"p is an automorphism of the separable closure carrying "+
						"the nonzero functions on U onto those of its image",
					By(
						frob.separable,
						frob.automorphism,
						nonzero,
						presheaf,
						object,
						image,
						EtaleRationalUnitsDef,
						tate_module.FieldAutomorphismUnitsIsomorphism.Read(M).At(separable, p, b.TermAs[Set[A]](
							"etale_chart_field(«separableField», U) ∖ {«separableField».zero}"), b.TermAs[Set[A]](
							"etale_chart_field(«separableField», «transport»(p).obj(U)) ∖ {«separableField».zero}"))))
			}))
		a.Show(
			"the transport is an automorphism of the site, carrying the "+
				"rational units to themselves and commuting with restriction",
			By(
				frob.sites,
				isomorphisms,
				frob.natural,
				At(
					site_isomorphism.SiteTransportDef,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_rational_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_rational_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«transport»(p)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"))))
	}),
})}
