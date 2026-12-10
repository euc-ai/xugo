// automorphism_sheaf_transports.go — an automorphism of the separable
// closure that keeps the two geometric charts transports the divisors and the
// roots of unity of the étale site of the geometric curve to themselves.

package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_automorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartAutomorphismDivisorsTransport — an automorphism p of the separable
// closure that keeps the two geometric charts transports the divisors of the
// étale site of the geometric curve to themselves, a divisor on an object
// going to the divisor on its image whose value at the image of a point is the
// value at the point.
// The functor conjuncts are ChartAutomorphismActs'; the closed points of the
// image of an object are the images of its closed points, so the carrying is
// an isomorphism of the divisors, read back through p; and the image of the
// transported morphism at the image of a point is the image of the image of
// the morphism there, so the carrying commutes with the pullback.
var ChartAutomorphismDivisorsTransport = chartAutomorphismDivisorsTransportThm{family.Add(registry.ProofEntry{
	Name: "ChartAutomorphismDivisorsTransport",
	Key:  "prop_5763960e8e31c546",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"«chartAutomorphism»(p)",
		},
		Conclusion: "site_transport(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_divisors(«separableField»), " +
			"    «divisorPullback», " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_divisors(«separableField»), " +
			"    «divisorPullback», " +
			"    curve_etale_automorphism(«separableField», p), " +
			"    «divisorTransport»)",
		Abbrev: Abbrev{
			// A divisor carried along p: its value at a point is its value at the preimage under p.
			{Name: "divisorTransport", Text: "λU:prod(set(A), prod(set(A), set(A))). " +
				"λD:(prod(set(A), set(A)) → int). " +
				"λQ:prod(set(A), set(A)). " +
				"    D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))"},
		},
	}, func(
		a *Argument,
		x Fact,
		p *Expr[symmetric_group.Permutation[A]],
		chart Fact,
	) {
		_, acts, sites := ReadChartAutomorphismActs(a, x, p, chart)
		separable := a.TermAs[FieldOps[A]]("«separableField»")
		forward := a.TermAs[Fun[pairClassPoint, pairClassPoint]]("lattice_pair_image(permutation_map(p))")
		backward := a.TermAs[Fun[pairClassPoint, pairClassPoint]](
			"lattice_pair_image(permutation_map(permutation_inverse(p)))")
		presheaf := a.Have(
			"the divisors are a presheaf of modules",
			"module_site_presheaf(int_ring, «etaleSite», etale_divisors(«separableField»), «divisorPullback»)",
			By(DivisorsPresheaf.Read(x)))
		points := a.Have(
			"a pair is a closed point of the image of an object "+
				"exactly when its preimage is a closed point of the object",
			Statement{
				Binders:    "∀V:prod(set(A), prod(set(A), set(A))). ∀Q:prod(set(A), set(A)).",
				Hypotheses: []string{"V ∈ «etaleSite».objects"},
				Conclusion: "Q ∈ " +
					"etale_chart_points(«separableField», curve_etale_automorphism(«separableField», p).obj(V)) ⇔ " +
					"lattice_pair_image(permutation_map(permutation_inverse(p)), Q) ∈ " +
					"etale_chart_points(«separableField», V)",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[siteObject]("V")
				Q := b.FixAs[pairClassPoint]("Q")
				object := b.Assume()
				b.Show(
					"the closed points of the image are the images of the closed points",
					By(
						object,
						acts[7].At(V),
						invertible_lattice_pair.LatticePairImageMember.At(
							p, b.TermAs[Set[pairClassPoint]]("etale_chart_points(«separableField», V)"), Q)))
			}))
		isomorphisms := a.Have(
			"at each object the carrying is an isomorphism of the divisors onto those of its image",
			Statement{
				Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"U ∈ «etaleSite».objects"},
				Conclusion: "module_isomorphism(int_ring, " +
					"    etale_divisors(«separableField», U), " +
					"    etale_divisors(«separableField», curve_etale_automorphism(«separableField», p).obj(U)), " +
					"    «divisorTransport»(U))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				object := b.Assume()
				imageU := b.TermAs[siteObject]("curve_etale_automorphism(«separableField», p).obj(U)")
				image := b.Have(
					"its image is an object",
					"curve_etale_automorphism(«separableField», p).obj(U) ∈ «etaleSite».objects",
					BySets(
						acts[2],
						GroupPremises(
							object,
							set_image.FunInImage.At(
								b.TermAs[Fun[siteObject, siteObject]](
									"curve_etale_automorphism(«separableField», p).obj"),
								b.TermAs[Set[siteObject]]("«etaleSite».objects"),
								U))))
				modules := b.Have(
					"the divisors of both are modules",
					"module_on(int_ring, etale_divisors(«separableField», U)) ∧ "+
						"module_on(int_ring, "+
						"    etale_divisors(«separableField», curve_etale_automorphism(«separableField», p).obj(U)))",
					By(
						object,
						image,
						At(site.ModulePresheafModule.Read(presheaf), U),
						At(site.ModulePresheafModule.Read(presheaf), imageU)))
				carried := b.Have(
					"a divisor of U carried along p is a divisor of its image",
					Statement{
						Binders:    "∀D:(prod(set(A), set(A)) → int).",
						Hypotheses: []string{"D ∈ etale_divisors(«separableField», U).carrier"},
						Conclusion: "«divisorTransport»(U, D) ∈ " +
							"etale_divisors(«separableField», curve_etale_automorphism(«separableField», p).obj(U)).carrier",
					},
					Derive(func(c *Argument) {
						D := c.FixAs[pairClassDivisor]("D")
						divisor := c.Assume()
						c.Show(
							"it is D read through the preimage, which carries the closed points of the image onto those of U",
							By(
								divisor,
								object,
								points.At(U),
								At(invertible_lattice_pair.LatticePairImageInverse, p),
								DivisorReindex.At(separable, U, imageU, forward, backward, D)))
					}))
				pointsBack := b.Have(
					"a pair is a closed point of U exactly when its image is a closed point of the image of U",
					"∀Q:prod(set(A), set(A)). "+
						"    Q ∈ etale_chart_points(«separableField», U) ⇔ "+
						"    lattice_pair_image(permutation_map(p), Q) ∈ "+
						"    etale_chart_points(«separableField», curve_etale_automorphism(«separableField», p).obj(U))",
					By(object, points.At(U), At(invertible_lattice_pair.LatticePairImageInverse, p)))
				onto := b.Have(
					"a divisor of the image of U is carried from its reading through p",
					Statement{
						Binders: "∀E:(prod(set(A), set(A)) → int).",
						Hypotheses: []string{
							"E ∈ " +
								"etale_divisors(«separableField», curve_etale_automorphism(«separableField», p).obj(U)).carrier",
						},
						Conclusion: "(λQ:prod(set(A), set(A)). E(lattice_pair_image(permutation_map(p), Q))) ∈ " +
							"etale_divisors(«separableField», U).carrier ∧ " +
							"«divisorTransport»(U, λQ:prod(set(A), set(A)). E(lattice_pair_image(permutation_map(p), Q))) = E",
					},
					Derive(func(c *Argument) {
						E := c.FixAs[pairClassDivisor]("E")
						divisor := c.Assume()
						c.Show(
							"read through p it is a divisor of U, and p undoes its preimage",
							By(
								divisor,
								pointsBack,
								At(invertible_lattice_pair.LatticePairImageInverse, p),
								DivisorReindex.At(separable, imageU, U, backward, forward, E)))
					}))
				bijective := b.Have(
					"so the carrying maps the divisors of U onto those of its image",
					"image(«divisorTransport»(U), etale_divisors(«separableField», U).carrier) = "+
						"etale_divisors(«separableField», curve_etale_automorphism(«separableField», p).obj(U)).carrier",
					BySets(carried, onto))
				oneToOne := b.Have(
					"and is one-to-one, a divisor being read back at the image of each point",
					"injective_on(etale_divisors(«separableField», U).carrier, «divisorTransport»(U))",
					By(functions.InjectiveOnDef, At(invertible_lattice_pair.LatticePairImageInverse, p)))
				linear := b.Have(
					"the carrying is additive and keeps integer multiples, coordinate by coordinate",
					"∀D E:(prod(set(A), set(A)) → int). "+
						"    «divisorTransport»(U, etale_divisors(«separableField», U).add(D, E)) = "+
						"    etale_divisors(«separableField», curve_etale_automorphism(«separableField», p).obj(U)).add( "+
						"        «divisorTransport»(U, D), «divisorTransport»(U, E)) ∧ "+
						"    (∀c:int. "+
						"        «divisorTransport»(U, etale_divisors(«separableField», U).smul(c, D)) = "+
						"        etale_divisors(«separableField», "+
						"            curve_etale_automorphism(«separableField», p).obj(U)).smul(c, "+
						"            «divisorTransport»(U, D)))",
					Simp(
						Fwd(EtaleDivisorsDef),
						Fwd(module_record.RestrictModuleDef),
						Fwd(module_record.RegularModuleDef)),
					By(object, points.At(U), At(curve_etale_automorphism.TransportValues, separable, p, U)))
				b.Show(
					"a linear bijection of the divisors of U onto those of its image",
					By(
						modules,
						carried,
						linear,
						oneToOne,
						bijective,
						At(
							module_homomorphism.ModuleIsomorphismDef,
							b.Term("int_ring"),
							b.Term("etale_divisors(«separableField», U)"),
							b.Term("etale_divisors(«separableField», curve_etale_automorphism(«separableField», p).obj(U))"),
							b.Term("«divisorTransport»(U)")),
						At(
							module_homomorphism.ModuleHomomorphismDef,
							b.Term("int_ring"),
							b.Term("etale_divisors(«separableField», U)"),
							b.Term("etale_divisors(«separableField», curve_etale_automorphism(«separableField», p).obj(U))"),
							b.Term("«divisorTransport»(U)"))))
			}))
		natural := a.Have(
			"the carrying commutes with the pullback of divisors",
			Statement{
				Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∀s:(prod(set(A), set(A)) → int).",
				Hypotheses: []string{
					"f ∈ «etaleSite».morphisms",
					"s ∈ etale_divisors(«separableField», f.target).carrier",
				},
				Conclusion: "«divisorTransport»(f.source, «divisorPullback»(f, s)) = " +
					"«divisorPullback»(curve_etale_automorphism(«separableField», p).map(f), " +
					"    «divisorTransport»(f.target, s))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[siteArrow]("f")
				b.Fix("s")
				given := b.Assume()
				source := b.TermAs[siteObject]("f.source")
				object := b.Have(
					"its source is an object",
					"f.source ∈ «etaleSite».objects",
					BySets(given))
				b.Do(Simp(Fwd(pointed_presheaf.CopresheafPullbackDef)), Funext())
				Q := b.FixAs[pairClassPoint]("Q")
				b.Show(
					"both sides read s at the image under f of the preimage of Q, which "+
						"is the preimage of the image of Q under the transported morphism",
					By(
						object,
						given,
						points.At(source, Q),
						acts[8].At(
							f, b.TermAs[pairClassPoint]("lattice_pair_image(permutation_map(permutation_inverse(p)), Q)")),
						At(invertible_lattice_pair.LatticePairImageInverse, p),
						curve_etale_automorphism.TransportValues.At(separable, p, source, f)))
			}))
		a.Show(
			"the transport is an automorphism of the site, carrying the divisors "+
				"isomorphically to the divisors and commuting with the pullback",
			By(
				sites,
				isomorphisms,
				natural,
				At(
					site_isomorphism.SiteTransportDef,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_divisors(«separableField»)"),
					a.Term("«divisorPullback»"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_divisors(«separableField»)"),
					a.Term("«divisorPullback»"),
					a.Term("curve_etale_automorphism(«separableField», p)"),
					a.Term("«divisorTransport»"))))
	}),
	Reading: "The divisors of the modules are integer functions on pairs of ideals; " +
		"the carrying reads a function at the preimage under p of each pair, which is " +
		"defined at every pair, the value off the closed points being zero for a divisor.",
})}

// ChartAutomorphismRootsOfUnityTransport — an automorphism p of the separable
// closure that keeps the two geometric charts transports the n-th roots of
// unity of the étale site of the geometric curve to themselves, a section
// going to its image under p: the n-th roots of unity of an object are the
// units n kills, p is an isomorphism of the units of each object onto those of
// its image (ChartAutomorphismUnitsTransport), and so carries the units n
// kills onto those of the image, isomorphically.
var ChartAutomorphismRootsOfUnityTransport = chartAutomorphismRootsOfUnityTransportThm{family.Add(registry.ProofEntry{
	Name: "ChartAutomorphismRootsOfUnityTransport",
	Key:  "prop_bd5e512d2c41fe5e",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A). ∀n:num.",
		Hypotheses: []string{
			"«chartAutomorphism»(p)",
		},
		Conclusion: "site_transport(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_roots_of_unity(«separableField», n), " +
			"    «pullback», " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_roots_of_unity(«separableField», n), " +
			"    «pullback», " +
			"    curve_etale_automorphism(«separableField», p), " +
			"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
	}, func(
		a *Argument,
		x Fact,
		p *Expr[symmetric_group.Permutation[A]],
		n *Expr[Nat],
		chart Fact,
	) {
		units := a.Have(
			"p transports the units of the site to themselves",
			"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    curve_etale_automorphism(«separableField», p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
			By(chart, ChartAutomorphismUnitsTransport.Read(x).At(p)))
		unitsTransport := SiteTransportClauses(
			a.Term("int_ring"),
			a.Term("«etaleSite»"),
			a.Term("«etaleCovers»"),
			a.Term("etale_units(«separableField»)"),
			a.Term("«pullback»"),
			a.Term("«etaleSite»"),
			a.Term("«etaleCovers»"),
			a.Term("etale_units(«separableField»)"),
			a.Term("«pullback»"),
			a.Term("curve_etale_automorphism(«separableField», p)"),
			a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"))
		automorphism := a.Have(
			"so p induces an automorphism of the site, carrying covering families onto covering families",
			"functor(«etaleSite», «etaleSite», curve_etale_automorphism(«separableField», p)) ∧ "+
				"injective_on(«etaleSite».objects, curve_etale_automorphism(«separableField», p).obj) ∧ "+
				"image(curve_etale_automorphism(«separableField», p).obj, «etaleSite».objects) = "+
				"«etaleSite».objects ∧ "+
				"injective_on(«etaleSite».morphisms, curve_etale_automorphism(«separableField», p).map) ∧ "+
				"image(curve_etale_automorphism(«separableField», p).map, «etaleSite».morphisms) = "+
				"«etaleSite».morphisms ∧ "+
				"(∀U:prod(set(A), prod(set(A), set(A))). "+
				"    U ∈ «etaleSite».objects ⇒ "+
				"    «etaleCovers»(curve_etale_automorphism(«separableField», p).obj(U)) = "+
				"    {image(curve_etale_automorphism(«separableField», p).map, S):set( "+
				"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | "+
				"        S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | "+
				"        S ∈ «etaleCovers»(U)})",
			By(units, unitsTransport))
		carried := a.Have(
			"and p is an isomorphism of the units of each object "+
				"onto the units of its image, commuting with restriction",
			"(∀U:prod(set(A), prod(set(A), set(A))). "+
				"    U ∈ «etaleSite».objects ⇒ "+
				"    module_isomorphism(int_ring, "+
				"        etale_units(«separableField», U), "+
				"        etale_units(«separableField», curve_etale_automorphism(«separableField», p).obj(U)), "+
				"        permutation_map(p))) ∧ "+
				"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀s:A. "+
				"    f ∈ «etaleSite».morphisms ∧ "+
				"    s ∈ etale_units(«separableField», «etaleSite».target(f)).carrier ⇒ "+
				"    permutation_map(p, f.map(s)) = "+
				"    curve_etale_automorphism(«separableField», p).map(f).map(permutation_map(p, s)))",
			By(units, unitsTransport))
		roots := a.Have(
			"the n-th roots of unity are a sheaf",
			"module_site_sheaf(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback»)",
			By(RootsOfUnitySheaf.Read(x).At(n)))
		modulesOver := site.ModulePresheafModule.Read(site.ModuleSheafPresheaf.Read(roots)).AsFact()
		isomorphisms := a.Have(
			"at each object p is an isomorphism of the n-th roots of unity onto those of the image",
			Statement{
				Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"U ∈ «etaleSite».objects"},
				Conclusion: "module_isomorphism(int_ring, " +
					"    etale_roots_of_unity(«separableField», n, U), " +
					"    etale_roots_of_unity(«separableField», " +
					"        n, " +
					"        curve_etale_automorphism(«separableField», p).obj(U)), " +
					"    permutation_map(p))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				object := b.Assume()
				onUnits := b.Have(
					"its image is an object, and p is an isomorphism of the units of U onto those of the image",
					"curve_etale_automorphism(«separableField», p).obj(U) ∈ «etaleSite».objects ∧ "+
						"module_isomorphism(int_ring, "+
						"    etale_units(«separableField», U), "+
						"    etale_units(«separableField», curve_etale_automorphism(«separableField», p).obj(U)), "+
						"    permutation_map(p))",
					By(object, automorphism, carried, set_image.FunInImage))
				unitsU := b.Term("etale_units(«separableField», U)")
				unitsImage := b.Term(
					"etale_units(«separableField», curve_etale_automorphism(«separableField», p).obj(U))")
				killedU := b.Term("{u:A | " +
					"    u ∈ etale_units(«separableField», U).carrier ∧ " +
					"    etale_units(«separableField», U).smul(int_of_num(n), u) = " +
					"    etale_units(«separableField», U).zero}")
				killedImage := b.Term("{u:A | " +
					"    u ∈ " +
					"    etale_units(«separableField», " +
					"        curve_etale_automorphism(«separableField», p).obj(U)).carrier ∧ " +
					"    etale_units(«separableField», curve_etale_automorphism(«separableField», p).obj(U)).smul( " +
					"        int_of_num(n), u) = " +
					"    etale_units(«separableField», curve_etale_automorphism(«separableField», p).obj(U)).zero}")
				torsion := b.Have(
					"so p carries the units n kills onto those of the image",
					"image(permutation_map(p), "+
						"    {u:A | "+
						"        u ∈ etale_units(«separableField», U).carrier ∧ "+
						"        etale_units(«separableField», U).smul(int_of_num(n), u) = "+
						"        etale_units(«separableField», U).zero}) = "+
						"{u:A | "+
						"    u ∈ "+
						"    etale_units(«separableField», "+
						"        curve_etale_automorphism(«separableField», p).obj(U)).carrier ∧ "+
						"    etale_units(«separableField», curve_etale_automorphism(«separableField», p).obj(U)).smul( "+
						"        int_of_num(n), u) = "+
						"    etale_units(«separableField», curve_etale_automorphism(«separableField», p).obj(U)).zero}",
					By(
						onUnits,
						int_ring.IntegerRingCarrierUniversal,
						At(
							module_homomorphism.IsomorphismKeepsTorsion,
							b.Term("int_ring"),
							unitsU,
							unitsImage,
							b.Term("permutation_map(p)"),
							b.Term("int_of_num(n)"))))
				rootsU := RootsOfUnityTorsion.At(b.TermAs[FieldOps[A]]("«separableField»"), n, U)
				rootsImage := RootsOfUnityTorsion.At(
					b.TermAs[FieldOps[A]]("«separableField»"),
					n,
					b.TermAs[siteObject]("curve_etale_automorphism(«separableField», p).obj(U)"))
				modules := b.Have(
					"the units n kills in U and in its image are the "+
						"n-th roots of unity there, modules among the units",
					"module_on(int_ring, "+
						"    restrict_module(etale_units(«separableField», U), "+
						"        {u:A | "+
						"            u ∈ etale_units(«separableField», U).carrier ∧ "+
						"            etale_units(«separableField», U).smul(int_of_num(n), u) = "+
						"            etale_units(«separableField», U).zero})) ∧ "+
						"module_on(int_ring, "+
						"    restrict_module( "+
						"        etale_units(«separableField», curve_etale_automorphism(«separableField», p).obj(U)), "+
						"        {u:A | "+
						"            u ∈ "+
						"            etale_units(«separableField», "+
						"                curve_etale_automorphism(«separableField», p).obj(U)).carrier ∧ "+
						"            etale_units(«separableField», "+
						"                curve_etale_automorphism(«separableField», p).obj(U)).smul(int_of_num(n), u) = "+
						"            etale_units(«separableField», "+
						"                curve_etale_automorphism(«separableField», p).obj(U)).zero})) ∧ "+
						"{u:A | "+
						"    u ∈ etale_units(«separableField», U).carrier ∧ "+
						"    etale_units(«separableField», U).smul(int_of_num(n), u) = "+
						"    etale_units(«separableField», U).zero} ⊆ "+
						"etale_units(«separableField», U).carrier",
					By(
						object,
						onUnits,
						modulesOver.At(U),
						modulesOver.At(b.TermAs[siteObject]("curve_etale_automorphism(«separableField», p).obj(U)")),
						rootsU,
						rootsImage,
						set_basic.SubsetDef))
				b.Show(
					"so p restricts to an isomorphism of the n-th roots of unity",
					By(
						torsion,
						onUnits,
						modules,
						rootsU,
						rootsImage,
						At(
							module_homomorphism.IsomorphismRestricts,
							b.Term("int_ring"),
							unitsU,
							unitsImage,
							b.Term("permutation_map(p)"),
							killedU,
							killedImage)))
			}))
		natural := a.Have(
			"p commutes with restriction of the n-th roots of unity, which are units",
			Statement{
				Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀s:A.",
				Hypotheses: []string{
					"f ∈ «etaleSite».morphisms",
					"s ∈ etale_roots_of_unity(«separableField», n, «etaleSite».target(f)).carrier",
				},
				Conclusion: "permutation_map(p, f.map(s)) = " +
					"curve_etale_automorphism(«separableField», p).map(f).map(permutation_map(p, s))",
			},
			By(carried, EtaleRootsOfUnityDef, module_record.RestrictModuleDef))
		a.Show(
			"the automorphism of the site with p on each object transports the n-th roots of unity",
			By(
				automorphism,
				isomorphisms,
				natural,
				SiteTransportClauses(
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_roots_of_unity(«separableField», n)"),
					a.Term("«pullback»"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_roots_of_unity(«separableField», n)"),
					a.Term("«pullback»"),
					a.Term("curve_etale_automorphism(«separableField», p)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"))))
	}),
})}
