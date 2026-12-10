// The core of a tuple of common refinements of the étale site of the
// geometric curve: the rings the base's charts and the images of the legs
// generate. The legs, read as morphisms from the core, are a tuple over the
// core that is its own core, and the first tuple is its pullback along the
// inclusion of the function field of the core.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/registry"
)

// etaleOverlapCoreTuple — the legs of a tuple of common refinements, read as morphisms from its core to their targets, form with the same members a tuple over the core whose own core is the core.
var etaleOverlapCoreTuple = etaleOverlapCoreTupleThm{family.Add(registry.ProofEntry{
	Name: "etaleOverlapCoreTuple",
	Key:  "prop_44cfda6af3a21e88",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num. " +
			"∀c:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))).",
		Hypotheses: []string{
			"c ∈ overlap_tuples(«etaleSite», S, p)",
		},
		Conclusion: "∃d:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
			"    d ∈ overlap_tuples(«etaleSite», S, p) ∧ " +
			"    «W»(d) = «core»(c, p) ∧ " +
			"    «core»(d, p) = «core»(c, p) ∧ " +
			"    (∀j:num. " +
			"        j ≤ p ⇒ " +
			"        fst(snd(d, j)) = fst(snd(c, j)) ∧ " +
			"        «leg»(d, j) = mk_morphism(«core»(c, p), «leg»(c, j).target, «leg»(c, j).map))",
	}, func(
		a *Argument,
		x Fact,
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		c *Expr[etaleOverlap],
		tuple Fact,
	) {
		etale := curve_etale_objects.ReadEtaleBase(a, x)
		M := etale.Curve.Ambient
		site, t, chart0, chart1 := etale.Separable, etale.Coordinate, etale.Chart0, etale.Chart1
		C := a.TermAs[category.CategoryOps[etaleChart, etaleArrow]]("«etaleSite»")
		zero := a.Ctx().Nat(0)
		legs := a.Have(
			"each leg of c is a morphism into the source of its member "+
				"whose map is a lift of the generic point to its target",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "fst(snd(c, j)) ∈ S ∧ " +
					"«leg»(c, j) ∈ «etaleSite».morphisms ∧ " +
					"«leg»(c, j).source = «W»(c) ∧ " +
					"«leg»(c, j).target = fst(snd(c, j)).source ∧ " +
					"fst(snd(c, j)).target = fst(snd(c, 0)).target ∧ " +
					"«leg»(c, j).map ∘ fst(snd(c, j)).map = «leg»(c, 0).map ∘ fst(snd(c, 0)).map ∧ " +
					"«leg»(c, j).target ∈ «etaleSite».objects ∧ " +
					"«leg»(c, j).map ∈ «placeLifts»(«separableField».carrier, «leg»(c, j).target)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				leg := b.TermAs[etaleArrow]("«leg»(c, j)")
				b.Show(
					"an entry of a tuple, whose leg is a morphism with a lift as its map",
					By(
						etale.Field,
						tuple,
						bound,
						curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, c, j),
						curve_etale_objects.EtaleArrowLift.At(site, t, chart0, chart1, leg),
						curve_etale_objects.EtaleCategoryMorphismIff.At(site, t, chart0, chart1, leg)))
			}))
		D, coreDef := a.LetAs[etaleChart]("D", "«core»(c, p)")
		composite := a.Have(
			"the core of c is an object, to which each leg map is a morphism from its target",
			"D ∈ «etaleSite».objects ∧ "+
				"(∀j:num. j ≤ p ⇒ mk_morphism(D, «leg»(c, j).target, «leg»(c, j).map) ∈ «etaleSite».morphisms)",
			By(
				M,
				legs,
				coreDef,
				curve_etale_places.CompositeChart.Read(x).At(
					p,
					a.TermAs[Fun[Nat, etaleChart]]("λj:num. «leg»(c, j).target"),
					a.TermAs[Fun[Nat, Fun[A, A]]]("λj:num. «leg»(c, j).map"))))
		d, dDef := a.LetAs[etaleOverlap](
			"d",
			"(p, "+
				"    λj:num. "+
				"        COND(j ≤ p, (fst(snd(c, j)), mk_morphism(D, «leg»(c, j).target, «leg»(c, j).map)), junk))")
		entries := a.Conjuncts(
			a.Have(
				"d has degree p, the members of c and, up to p, the legs of c read from the core",
				"fst(d) = p ∧ "+
					"(∀j:num. "+
					"    j ≤ p ⇒ "+
					"    fst(snd(d, j)) = fst(snd(c, j)) ∧ "+
					"    «leg»(d, j) = mk_morphism(D, «leg»(c, j).target, «leg»(c, j).map)) ∧ "+
					"(∀j:num. p < j ⇒ snd(d, j) = junk)",
				dDef.Rw(),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				SplitConjAll(
					Case(
						"the degree is p",
						Refl()),
					Case(
						"an entry up to p keeps its member and reads its leg from the core",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							bound := b.Assume()
							b.Show(
								"the first branch of the conditional",
								CondRewrite(),
								Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
								By(bound))
						})),
					Case(
						"the entries past p are junk",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							outside := b.Assume()
							b.Show(
								"past the degree the conditional takes its second branch",
								CondRewrite(),
								By(outside, nat_order.NotLessEq))
						})))),
			"d has degree p",
			"up to p it keeps the members of c and reads their legs from the core",
			"its entries past p are junk")
		zeroBound := a.Have(
			"0 is at most p",
			"0 ≤ p",
			By(nat_order.ZeroLessEq))
		entryConditions := a.Have(
			"each entry of d pairs a member of S with a morphism "+
				"from the core into its source, with one composite",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "fst(snd(d, j)) ∈ S ∧ " +
					"«leg»(d, j) ∈ «etaleSite».morphisms ∧ " +
					"«etaleSite».target(«leg»(d, j)) = «etaleSite».source(fst(snd(d, j))) ∧ " +
					"«etaleSite».source(«leg»(d, j)) = «etaleSite».source(«leg»(d, 0)) ∧ " +
					"«etaleSite».compose(fst(snd(d, j)), «leg»(d, j)) = " +
					"«etaleSite».compose(fst(snd(d, 0)), «leg»(d, 0))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				here := b.Conjuncts(
					GroupPremises(bound, entries[1].At(j)),
					"the j-th member of d is that of c",
					"the j-th leg of d is that of c read from the core")
				first := b.Conjuncts(
					GroupPremises(zeroBound, entries[1].At(zero)),
					"the first member of d is that of c",
					"the first leg of d is that of c read from the core")
				b.Show(
					"read by the operations of the site, the entries of d are those of c started at the core",
					here[0].Rw(),
					here[1].Rw(),
					first[0].Rw(),
					first[1].Rw(),
					Simp(
						Fwd(curve_etale_objects.EtaleCategoryOperations),
						Fwd(category.TripleSourceDef),
						Fwd(category.TripleTargetDef),
						Fwd(category.TripleMapDef)),
					By(bound, zeroBound, legs.At(j), legs.At(zero), composite))
			}))
		isTuple := a.Have(
			"d is a tuple of common refinements",
			"d ∈ overlap_tuples(«etaleSite», S, p)",
			By(entries[0], entries[2], entryConditions, cech_complex.InOverlapTuples.At(C, S, p, d)))
		firstLeg := a.Conjuncts(
			GroupPremises(zeroBound, entries[1].At(zero)),
			"the first member of d is that of c",
			"the first leg of d is that of c read from the core")
		overCore := a.Have(
			"d lives over the core, where its first leg starts",
			"«W»(d) = D",
			By(
				firstLeg[1],
				cech_complex.OverlapSourceDef,
				curve_etale_objects.EtaleCategoryOperations.At(
					site,
					t,
					chart0,
					chart1,
					a.TermAs[etaleArrow]("«leg»(d, 0)"),
					a.TermAs[etaleArrow]("«leg»(d, 0)"),
					D),
				category.TripleSourceDef))
		sameLegs := a.Have(
			"the legs of d have the maps and the targets of those of c",
			"∀j:num. j ≤ p ⇒ «leg»(d, j).map = «leg»(c, j).map ∧ «leg»(d, j).target = «leg»(c, j).target",
			By(entries[1], category.TripleTargetDef, category.TripleMapDef))
		sameImages := a.Have(
			"so at each j ≤ p the legs of d and c carry the rings of their targets to the same images",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "image(«leg»(d, j).map, fst(«leg»(d, j).target)) = " +
					"image(«leg»(c, j).map, fst(«leg»(c, j).target)) ∧ " +
					"image(«leg»(d, j).map, fst(snd(«leg»(d, j).target))) = " +
					"image(«leg»(c, j).map, fst(snd(«leg»(c, j).target))) ∧ " +
					"image(«leg»(d, j).map, snd(snd(«leg»(d, j).target))) = " +
					"image(«leg»(c, j).map, snd(snd(«leg»(c, j).target)))",
			},
			By(sameLegs))
		images := a.Have(
			"and the unions of those images over j ≤ p are the same",
			"⋃{image(«leg»(d, j).map, fst(«leg»(d, j).target)):set(A) | j:num | j ≤ p} = "+
				"⋃{image(«leg»(c, j).map, fst(«leg»(c, j).target)):set(A) | j:num | j ≤ p} ∧ "+
				"⋃{image(«leg»(d, j).map, fst(snd(«leg»(d, j).target))):set(A) | j:num | j ≤ p} = "+
				"⋃{image(«leg»(c, j).map, fst(snd(«leg»(c, j).target))):set(A) | j:num | j ≤ p} ∧ "+
				"⋃{image(«leg»(d, j).map, snd(snd(«leg»(d, j).target))):set(A) | j:num | j ≤ p} = "+
				"⋃{image(«leg»(c, j).map, snd(snd(«leg»(c, j).target))):set(A) | j:num | j ≤ p}",
			By(sameImages, set_algebra.IndexedUnionsCongruence))
		a.Take(d)
		a.Show(
			"d is a tuple over the core, its own core, with the members and leg maps of c",
			By(isTuple, overCore, images, coreDef, entries[1]))
	}),
})}

// etaleOverlapCorePull — a tuple of common refinements is the pullback of the tuple its legs make over its core, along the inclusion of the function field of the core: that inclusion is a morphism, the core's chart rings lying in those of the object the tuple lives over, and it leaves each leg map unchanged.
var etaleOverlapCorePull = etaleOverlapCorePullThm{family.Add(registry.ProofEntry{
	Name: "etaleOverlapCorePull",
	Key:  "prop_dbd251828a44ad0a",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num. " +
			"∀c d:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))).",
		Hypotheses: []string{
			"c ∈ overlap_tuples(«etaleSite», S, p)",
			"d ∈ overlap_tuples(«etaleSite», S, p)",
			"«W»(d) = «core»(c, p)",
			"∀j:num. " +
				"    j ≤ p ⇒ " +
				"    fst(snd(d, j)) = fst(snd(c, j)) ∧ " +
				"    «leg»(d, j) = mk_morphism(«core»(c, p), «leg»(c, j).target, «leg»(c, j).map)",
		},
		Conclusion: "«factor»(c, d, «inclusion»(«W»(c), «core»(c, p)))",
	}, func(
		a *Argument,
		curveFact Fact,
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		c, d *Expr[etaleOverlap],
		cTuple, dTuple, overCore, entries Fact,
	) {
		etale := curve_etale_objects.ReadEtaleBase(a, curveFact)
		M := etale.Curve.Ambient
		site, ringSite, t := etale.Separable, etale.Ring, etale.Coordinate
		chart0, chart1 := etale.Chart0, etale.Chart1
		C := a.TermAs[category.CategoryOps[etaleChart, etaleArrow]]("«etaleSite»")
		zero := a.Ctx().Nat(0)
		D, coreDef := a.LetAs[etaleChart]("D", "«core»(c, p)")
		U, wDef := a.LetAs[etaleChart]("U", "«W»(c)")
		legs := a.Have(
			"each leg of c starts at U and carries the chart rings of its target "+
				"into those of U, and each leg of d is a morphism from the core",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "«leg»(c, j) ∈ «etaleSite».morphisms ∧ " +
					"«leg»(c, j).source = U ∧ " +
					"«leg»(c, j).map ∈ «placeLifts»(«separableField».carrier, «leg»(c, j).target) ∧ " +
					"image(«leg»(c, j).map, fst(«leg»(c, j).target)) ⊆ fst(U) ∧ " +
					"image(«leg»(c, j).map, fst(snd(«leg»(c, j).target))) ⊆ fst(snd(U)) ∧ " +
					"mk_morphism(D, «leg»(c, j).target, «leg»(c, j).map) ∈ «etaleSite».morphisms ∧ " +
					"«leg»(d, j) = mk_morphism(D, «leg»(c, j).target, «leg»(c, j).map)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				leg := b.TermAs[etaleArrow]("«leg»(c, j)")
				here := b.Conjuncts(
					GroupPremises(bound, entries.At(j)),
					"the j-th member of d is that of c",
					"the j-th leg of d is the leg of c read from the core")
				dPart := b.Have(
					"the leg of d, which is the leg of c read from the core, is a morphism",
					"mk_morphism(D, «leg»(c, j).target, «leg»(c, j).map) ∈ «etaleSite».morphisms",
					here[1].RwRev(),
					By(dTuple, bound, curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, d, j)))
				b.Show(
					"an entry of a tuple, whose leg is a morphism with a lift as its map",
					By(
						etale.Field,
						cTuple,
						bound,
						wDef,
						here[1],
						dPart,
						curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, c, j),
						curve_etale_objects.EtaleArrowLift.At(site, t, chart0, chart1, leg),
						curve_etale_objects.EtaleSiteArrowIff.At(site, t, chart0, chart1, leg),
						curve_etale_objects.EtaleChartEmbeddingDef))
			}))
		zeroBound := a.Have(
			"0 is at most p",
			"0 ≤ p",
			By(nat_order.ZeroLessEq))
		first := a.Conjuncts(
			GroupPremises(zeroBound, legs.At(zero)),
			"the first leg of c is a morphism",
			"it starts at U",
			"its map is a lift of the generic point to its target",
			"it carries the first chart ring of its target into that of U",
			"and the second into the second",
			"the first leg of d is a morphism",
			"the first leg of d is that of c read from the core")
		wObject := a.Have(
			"c lives over an object, whose chart rings are subrings holding the base's charts",
			"U ∈ «etaleSite».objects ∧ "+
				"subring(field_ring(«separableField»), fst(U)) ∧ "+
				"subring(field_ring(«separableField»), fst(snd(U))) ∧ "+
				"«geometricChart0» ⊆ fst(U) ∧ "+
				"«geometricChart1» ⊆ fst(snd(U))",
			By(
				M,
				first[0],
				first[1],
				curve_etale_objects.EtaleCategoryMorphismIff.At(
					site, t, chart0, chart1, a.TermAs[etaleArrow]("«leg»(c, 0)")),
				curve_etale_objects.PlaceChartRings.Read(curveFact).At(U)))
		coreObject := a.Have(
			"the core is an object, whose chart rings lie in its function field and in the ambient field",
			"D ∈ «etaleSite».objects ∧ "+
				"fst(D) ⊆ etale_chart_field(«separableField», D) ∧ "+
				"fst(snd(D)) ⊆ etale_chart_field(«separableField», D) ∧ "+
				"fst(D) ⊆ «separableField».carrier ∧ "+
				"«separableField».zero ∈ etale_chart_field(«separableField», D)",
			BySets(
				first[5],
				curve_etale_objects.PlaceChartRings.Read(curveFact).At(D),
				field.SubfieldSubset.At(site, a.TermAs[Set[A]]("etale_chart_field(«separableField», D)")),
				field.SubfieldZero.At(site, a.TermAs[Set[A]]("etale_chart_field(«separableField», D)"))))
		generators := a.Have(
			"the base's charts and the images of the legs of c lie in the chart rings of U",
			"«geometricChart0» ∪ ⋃{image(«leg»(c, j).map, fst(«leg»(c, j).target)):set(A) | j:num | j ≤ p} ⊆ "+
				"fst(U) ∧ "+
				"«geometricChart1» ∪ "+
				"⋃{image(«leg»(c, j).map, fst(snd(«leg»(c, j).target))):set(A) | j:num | j ≤ p} ⊆ "+
				"fst(snd(U))",
			BySets(legs, wObject))
		inside := a.Have(
			"so the chart rings of the core, which those generate, lie in the chart rings of U",
			"fst(D) ⊆ fst(U) ∧ fst(snd(D)) ⊆ fst(snd(U))",
			coreDef.Rw(),
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(
				wObject,
				generators,
				algebraic_element.GeneratedSubringLeast.At(
					ringSite,
					chart0,
					a.TermAs[Set[A]]("⋃{image(«leg»(c, j).map, fst(«leg»(c, j).target)):set(A) | j:num | j ≤ p}"),
					a.TermAs[Set[A]]("fst(U)")),
				algebraic_element.GeneratedSubringLeast.At(
					ringSite,
					chart1,
					a.TermAs[Set[A]]("⋃{image(«leg»(c, j).map, fst(snd(«leg»(c, j).target))):set(A) | j:num | j ≤ p}"),
					a.TermAs[Set[A]]("fst(snd(U))"))))
		embed, embedDef := a.LetAs[Fun[A, A]](
			"ε",
			"normalize_on(etale_chart_field(«separableField», D), «separableField».zero, λx:A. x)")
		embedded := a.Have(
			"the inclusion of the function field of the core is a lift of the "+
				"generic point that keeps the chart rings of the core, inside those of U",
			"ε ∈ «placeLifts»(«separableField».carrier, D) ∧ "+
				"image(ε, fst(D)) ⊆ fst(U) ∧ "+
				"image(ε, fst(snd(D))) ⊆ fst(snd(U))",
			By(
				M,
				embedDef,
				coreObject,
				curve_etale_places.PlaceInclusionLift.Read(curveFact).At(
					D, a.TermAs[Set[A]]("«separableField».carrier")),
				a.Have(
					"on the chart rings of the core the inclusion is the identity",
					"image(ε, fst(D)) ⊆ fst(U) ∧ image(ε, fst(snd(D))) ⊆ fst(snd(U))",
					BySets(
						coreObject,
						inside,
						a.Have(
							"the inclusion fixes the function field of the core",
							"∀x:A. x ∈ etale_chart_field(«separableField», D) ⇒ ε(x) = x",
							Derive(func(b *Argument) {
								x := b.FixAs[A]("x")
								member := b.Assume()
								b.Show(
									"inside its field the normalized identity is the identity",
									By(
										member,
										embedDef,
										functions.NormalizeOnIn.At(
											b.TermAs[Set[A]]("etale_chart_field(«separableField», D)"),
											b.TermAs[A]("«separableField».zero"),
											b.TermAs[Fun[A, A]]("λx:A. x"),
											x)))
							}))))))
		h := a.TermAs[etaleArrow]("mk_morphism(U, D, ε)")
		arrow := a.Have(
			"so the inclusion is a morphism from U to the core",
			"mk_morphism(U, D, ε) ∈ «etaleSite».morphisms",
			By(
				M,
				wObject,
				coreObject,
				embedded,
				curve_etale_places.GenericLiftMorphism.Read(curveFact).At(U, D, embed)))
		restored := a.Have(
			"followed by the inclusion, each leg of d is the leg of c",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "fst(snd(c, j)) = fst(snd(d, j)) ∧ " +
					"«leg»(c, j) = «etaleSite».compose(«leg»(d, j), mk_morphism(U, D, ε))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				leg := b.TermAs[etaleArrow]("«leg»(c, j)")
				here := b.Conjuncts(
					GroupPremises(bound, legs.At(j)),
					"the leg of c is a morphism",
					"it starts at U",
					"its map is a lift of the generic point to its target",
					"it carries the first chart ring of its target into that of U",
					"and the second into the second",
					"the leg of d is a morphism",
					"the leg of d is the leg of c read from the core")
				lifted := b.Conjuncts(
					b.Unfolded(here[2], curve_etale_objects.EtalePlaceLiftsDef),
					"the leg map is zero off the function field of its target",
					"it is a ring homomorphism into the ambient field",
					"it fixes the base's charts",
					"it carries a chart ring of its target into the ambient field")
				values := b.Have(
					"the leg map takes the function field of its target into that of the core",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ etale_chart_field(«separableField», «leg»(c, j).target)"},
						Conclusion: "«leg»(c, j).map(x) ∈ etale_chart_field(«separableField», D)",
					},
					Derive(func(q *Argument) {
						x := q.FixAs[A]("x")
						member := q.Assume()
						embedding := q.Conjuncts(
							q.Unfolded(
								q.Have(
									"read from the core, the leg map is an embedding of function fields",
									"etale_chart_embedding(«separableField», "+
										"    «geometricChart0», "+
										"    «geometricChart1», "+
										"    D, "+
										"    «leg»(c, j).target, "+
										"    «leg»(c, j).map)",
									By(
										here[5],
										curve_etale_objects.EtaleSiteArrowIff.At(
											site,
											t,
											chart0,
											chart1,
											q.TermAs[etaleArrow]("mk_morphism(D, «leg»(c, j).target, «leg»(c, j).map)")))),
								curve_etale_objects.EtaleChartEmbeddingDef),
							"the map is zero off the function field of the target",
							"it is a ring homomorphism into the function field of the core",
							"it fixes the base's charts",
							"it maps the first chart ring into that of the core",
							"and the second into the second")
						q.Show(
							"a ring homomorphism takes its values in its codomain",
							By(member, ring_homomorphism.MapIn.Read(embedding[1]).AsFact().At(x)))
					}))
				sameMap := b.Have(
					"followed by the inclusion, the leg map is unchanged",
					"ε ∘ «leg»(c, j).map = «leg»(c, j).map",
					Funext(),
					Derive(func(q *Argument) {
						x := q.FixAs[A]("x")
						fieldD := q.TermAs[Set[A]]("etale_chart_field(«separableField», D)")
						zeroSite := q.TermAs[A]("«separableField».zero")
						identity := q.TermAs[Fun[A, A]]("λx:A. x")
						q.Cases(q.Term("x ∈ etale_chart_field(«separableField», «leg»(c, j).target)"))
						q.When(
							"inside the function field of its target the leg map "+
								"lands in that of the core, which the inclusion fixes",
							func(r *Argument, inside Fact) {
								r.Show(
									"the inclusion is the identity on the function field of the core",
									Simp(Fwd(functions.ComposeApply)),
									By(
										inside,
										values.At(x),
										embedDef,
										functions.NormalizeOnIn.At(fieldD, zeroSite, identity, r.TermAs[A]("«leg»(c, j).map(x)"))))
							})
						q.Otherwise(
							"outside it the leg map is zero, which the inclusion fixes",
							func(r *Argument, outside Fact) {
								r.Show(
									"zero lies in the function field of the core",
									Simp(Fwd(functions.ComposeApply)),
									By(
										outside,
										lifted[0],
										embedDef,
										coreObject,
										functions.NormalizeOnOut.At(
											r.TermAs[Set[A]]("etale_chart_field(«separableField», «leg»(c, j).target)"),
											zeroSite,
											r.TermAs[Fun[A, A]]("«leg»(c, j).map"),
											x),
										functions.NormalizeOnIn.At(fieldD, zeroSite, identity, zeroSite)))
							})
					}))
				b.Show(
					"the leg of d followed by the inclusion has the ends and the map of the leg of c",
					here[6].Rw(),
					Simp(Fwd(curve_etale_objects.EtaleCategoryOperations)),
					sameMap.Rw(),
					By(
						here[1],
						entries.At(j),
						bound,
						At(
							category.MorphismTripleData.Ext,
							leg,
							b.TermAs[etaleArrow]("mk_morphism(U, «leg»(c, j).target, «leg»(c, j).map)"))))
			}))
		pulled := a.Have(
			"so c is the pullback of d along the inclusion",
			"c = overlap_pull(«etaleSite», d, mk_morphism(U, D, ε))",
			By(cTuple, dTuple, restored, cech_complex.OverlapPullIff.At(C, S, p, c, d, h)))
		a.Show(
			"the inclusion is a morphism from U to the object d lives over, along which c is the pullback of d",
			Simp(Fwd(curve_etale_objects.EtaleCategoryOperations)),
			By(arrow, pulled, overCore, wDef, coreDef, embedDef))
	}),
})}
