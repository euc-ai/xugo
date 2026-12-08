// generic_tuple_lift.go — the lift of a tuple of the field's site over the
// image of a family of morphisms to a tuple of the curve's site with
// prescribed members.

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
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_basis"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// The morphisms and tuples of the field's site, the two sites as categories,
// and taking function fields as a functor between them.
type (
	fieldArrow     = MorphismTriple[Set[A], Fun[A, A]]
	fieldOverlap   = Prod[Nat, Fun[Nat, Prod[fieldArrow, fieldArrow]]]
	curveCategory  = category.CategoryOps[etaleChart, etaleArrow]
	fieldCategory  = category.CategoryOps[Set[A], fieldArrow]
	genericFunctor = category.FunctorOps[etaleChart, etaleArrow, Set[A], fieldArrow]
)

// EtaleGenericTupleLift — Every tuple of the field's site over the image of a family S of morphisms into one object lifts, with prescribed members, to a tuple of the étale site of the geometric curve: its legs are embeddings of the members' function fields in one field L, so lifts of the generic point to the members' sources (FieldArrowGenericLift); an object of function field L and the members' sources, read through the legs, generate an object of function field L (CompositeChart) with morphisms to the members' sources whose maps are the legs, and composed with the members they agree, taking function fields being faithful.
var EtaleGenericTupleLift = etaleGenericTupleLiftThm{family.Add(registry.ProofEntry{
	Name: "EtaleGenericTupleLift",
	Key:  "prop_78ddbeee6d5fc791",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num. " +
			"∀y:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
			"∀u:(num → morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)).",
		Hypotheses: []string{
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"    f ∈ S ⇒ f ∈ «etaleSite».morphisms ∧ «etaleSite».target(f) = U",
			"y ∈ overlap_tuples(«fieldSite», image(«generic».map, S), p)",
			"∀j:num. j ≤ p ⇒ u(j) ∈ S ∧ «generic».map(u(j)) = fst(snd(y, j))",
		},
		Conclusion: "∃c:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
			"    c ∈ overlap_tuples(«etaleSite», S, p) ∧ " +
			"    overlap_image(«generic», c) = y ∧ " +
			"    (∀j:num. j ≤ p ⇒ fst(snd(c, j)) = u(j))",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		y *Expr[fieldOverlap],
		u *Arrow[Nat, etaleArrow],
		inS, tuple, members Fact,
	) {
		M := smooth_curve.GeometricCurveAmbientField.Read(x)
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		F := a.TermAs[FieldOps[A]]("«separableField»")
		G := a.TermAs[Set[A]]("«geometricField»")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		t := a.TermAs[A]("X.coordinate")
		curveSite := a.TermAs[curveCategory]("«etaleSite»")
		fieldSite := a.TermAs[fieldCategory]("«fieldSite»")
		generic := a.TermAs[genericFunctor]("«generic»")
		image := a.TermAs[Set[fieldArrow]]("image(«generic».map, S)")
		L := a.TermAs[Set[A]]("overlap_source(«fieldSite», y)")
		sites := a.Have(
			"the field's site is a category, and taking function fields is a faithful functor to it",
			"category(«fieldSite») ∧ "+
				"functor(«etaleSite», «fieldSite», «generic») ∧ "+
				"faithful_functor(«etaleSite», «fieldSite», «generic»)",
			By(
				M,
				EtaleGenericFibreFunctor.Read(x),
				etaleGenericFibreFaithful.Read(x),
				field_etale_site.FieldEtaleCategory))
		sitesParts := a.Conjuncts(
			sites,
			"the field's site is a category",
			"taking function fields is a functor",
			"and a faithful one")
		sourceObject := a.Have(
			"the object L the tuple y lives over is an object of the field's site",
			"overlap_source(«fieldSite», y) ∈ «fieldSite».objects",
			By(tuple, sites, cech_complex.OverlapSourceObject.At(fieldSite, image, p, y)))
		W, chart := a.ObtainAs[etaleChart](
			"a finite separable extension of the geometric "+
				"function field, L is the function field of an object W",
			"∃W:prod(set(A), prod(set(A), set(A))). "+
				"    W ∈ «etaleSite».objects ∧ "+
				"    etale_chart_field(«separableField», W) = overlap_source(«fieldSite», y)",
			By(
				sourceObject,
				curve_etale_basis.SeparableExtensionHasChart.Read(x).At(L),
				field_etale_site.FieldEtaleObjectIff.At(ambient, G, L)))
		legs := a.Have(
			"each leg of y is a morphism of the field's site from "+
				"L to the function field of the source of its member",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "u(j).source ∈ «etaleSite».objects ∧ " +
					"snd(snd(y, j)) ∈ «fieldSite».morphisms ∧ " +
					"snd(snd(y, j)).source = overlap_source(«fieldSite», y) ∧ " +
					"snd(snd(y, j)).target = etale_chart_field(«separableField», u(j).source)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				member := b.TermAs[etaleArrow]("u(j)")
				isMember := b.Have(
					"the member u(j) is a morphism with image the j-th member of y",
					"u(j) ∈ «etaleSite».morphisms ∧ «generic».map(u(j)) = fst(snd(y, j))",
					By(within, members.At(j), inS.At(member)))
				memberParts := b.Conjuncts(
					isMember,
					"u(j) is a morphism",
					"its image is the j-th member of y")
				ends := b.Have(
					"its image starts at the image of its source",
					"«fieldSite».source(«generic».map(u(j))) = «generic».obj(«etaleSite».source(u(j)))",
					By(isMember, sites, category.FunctorMapEnds.At(curveSite, fieldSite, generic, member)))
				memberSource := b.Have(
					"so the j-th member of y starts at the function field of the source of u(j)",
					"«fieldSite».source(fst(snd(y, j))) = etale_chart_field(«separableField», u(j).source)",
					memberParts[1].RwRev(),
					By(ends, EtaleGenericFibreDef.At(F)))
				memberFacts := b.Have(
					"u(j) is a morphism from an object",
					"u(j) ∈ «etaleSite».morphisms ∧ "+
						"u(j).source ∈ «etaleSite».objects ∧ "+
						"«fieldSite».source(fst(snd(y, j))) = etale_chart_field(«separableField», u(j).source)",
					By(
						memberSource,
						isMember,
						curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, member)))
				legOfY := b.Have(
					"the j-th leg of y is a morphism from L into the source of the j-th member",
					"snd(snd(y, j)) ∈ «fieldSite».morphisms ∧ "+
						"«fieldSite».target(snd(snd(y, j))) = «fieldSite».source(fst(snd(y, j))) ∧ "+
						"«fieldSite».source(snd(snd(y, j))) = overlap_source(«fieldSite», y)",
					By(
						within,
						tuple,
						cech_complex.InOverlapTuples.At(fieldSite, image, p, y),
						cech_complex.OverlapSourceDef.At(fieldSite, y)))
				b.Show(
					"the field's site reads the ends of a morphism off the triple",
					BySets(
						legOfY,
						memberFacts,
						cech_complex.OverlapSourceDef.At(fieldSite, y),
						field_etale_site.FieldEtaleSiteDef.At(ambient, G)))
			}))
		V, sources := a.LetAs[Fun[Nat, etaleChart]]("V", "λi:num. COND(i ≤ p, u(i).source, W)")
		τ, lifts := a.LetAs[Fun[Nat, Fun[A, A]]](
			"τ",
			"λi:num. "+
				"    COND(i ≤ p, "+
				"        «lift»(snd(snd(y, i)), u(i).source), "+
				"        normalize_on(etale_chart_field(«separableField», W), «separableField».zero, λx:A. x))")
		chartParts := a.Conjuncts(
			chart,
			"W is an object",
			"of function field L")
		readings := a.Have(
			"below p, V(j) is the source of the j-th member and τ(j) the lift of the j-th leg",
			"∀j:num. j ≤ p ⇒ V(j) = u(j).source ∧ τ(j) = «lift»(snd(snd(y, j)), u(j).source)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				within := b.Assume()
				b.Show(
					"by the definitions of V and τ",
					By(within, lifts, sources))
			}))
		liftsAreLifts := a.Have(
			"the sources of the members and W, with the legs and "+
				"the inclusion of L, are lifts of the generic point",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p + 1"},
				Conclusion: "V(j) ∈ «etaleSite».objects ∧ τ(j) ∈ «placeLifts»(«separableField».carrier, V(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Assume()
				b.Cases(b.Term("j ≤ p"))
				b.When(
					"below p, the j-th leg into the source of the j-th member gives a lift",
					func(c *Argument, within Fact) {
						c.Show(
							"by the lift of a morphism of the field's site",
							By(
								within,
								lifts,
								sources,
								legs.At(j),
								FieldArrowGenericLift.Read(x).At(
									c.TermAs[etaleChart]("u(j).source"),
									c.TermAs[fieldArrow]("snd(snd(y, j))"))))
					})
				b.Otherwise(
					"at p + 1, the inclusion of the function field of W is a lift",
					func(c *Argument, beyond Fact) {
						inField := c.Have(
							"the first chart ring of W lies in the separable field",
							"fst(W) ⊆ «separableField».carrier",
							BySets(
								chart,
								curve_etale_objects.SeparableFieldOn.Read(x),
								curve_etale_objects.EtaleChartPairRings.At(F, t, chart0, chart1, W)))
						c.Show(
							"by the inclusion lift",
							By(
								beyond,
								lifts,
								sources,
								inField,
								chart,
								curve_etale_places.PlaceInclusionLift.Read(x).At(W, c.TermAs[Set[A]]("«separableField».carrier"))))
					})
			}))
		Z, generated := a.LetAs[etaleChart](
			"Z",
			"(generated_subring(field_ring(«separableField»), "+
				"        «geometricChart0», "+
				"        ⋃{image(τ(j), fst(V(j))):set(A) | j:num | j ≤ p + 1}), "+
				"    generated_subring(field_ring(«separableField»), "+
				"        «geometricChart1», "+
				"        ⋃{image(τ(j), fst(snd(V(j)))):set(A) | j:num | j ≤ p + 1}), "+
				"    generated_subring(field_ring(«separableField»), "+
				"        «geometricOverlap», "+
				"        ⋃{image(τ(j), snd(snd(V(j)))):set(A) | j:num | j ≤ p + 1}))")
		composite := a.Have(
			"their images generate an object Z, with morphisms to the V(j) whose maps are the τ(j)",
			"Z ∈ «etaleSite».objects ∧ "+
				"(∀j:num. j ≤ p + 1 ⇒ mk_morphism(Z, V(j), τ(j)) ∈ «etaleSite».morphisms)",
			By(
				liftsAreLifts,
				generated,
				curve_etale_places.CompositeChart.Read(x).At(a.TermAs[Nat]("p + 1"), V, τ)))
		compositeParts := a.Conjuncts(
			composite,
			"Z is an object",
			"each τ(j) is a morphism from Z to V(j)")
		images := a.Have(
			"each τ(j) carries the first chart ring of V(j) into L",
			"∀j:num. j ≤ p + 1 ⇒ image(τ(j), fst(V(j))) ⊆ overlap_source(«fieldSite», y)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Assume()
				b.Cases(b.Term("j ≤ p"))
				b.When(
					"below p, τ(j) is the j-th leg, whose values lie in L",
					func(c *Argument, within Fact) {
						reading := c.Conjuncts(
							GroupPremises(within, readings.At(j)),
							"V(j) is the source of the j-th member",
							"τ(j) is the lift of the j-th leg")
						values := c.Have(
							"the j-th leg carries the function field of the source of u(j) into L",
							Statement{
								Binders:    "∀x:A.",
								Hypotheses: []string{"x ∈ etale_chart_field(«separableField», u(j).source)"},
								Conclusion: "snd(snd(y, j)).map(x) ∈ overlap_source(«fieldSite», y)",
							},
							Derive(func(e *Argument) {
								e.FixAs[A]("x")
								inField := e.Assume()
								leg := e.Conjuncts(
									e.Have(
										"the leg is a ring homomorphism from the function field of the source of u(j) to L",
										"ring_homomorphism(restrict_ring(field_ring(X.ambient), snd(snd(y, j)).target), "+
											"    restrict_ring(field_ring(X.ambient), snd(snd(y, j)).source), "+
											"    snd(snd(y, j)).map) ∧ "+
											"snd(snd(y, j)).target = etale_chart_field(«separableField», u(j).source) ∧ "+
											"snd(snd(y, j)).source = overlap_source(«fieldSite», y)",
										By(
											within,
											legs.At(j),
											field_etale_site.FieldEtaleArrowIff.At(
												ambient,
												G,
												e.TermAs[fieldArrow]("snd(snd(y, j))")))),
									"the leg is a ring homomorphism",
									"it ends at the function field of the source of u(j)",
									"it starts at L")
								e.Show(
									"a ring homomorphism keeps its values in its target",
									By(leg[1], leg[2], inField, leg[0], ring_homomorphism.MapIn.Read(leg[0])))
							}))
						firstChart := c.Have(
							"the first chart ring of the source of u(j) lies in its function field",
							"fst(u(j).source) ⊆ etale_chart_field(«separableField», u(j).source)",
							BySets(
								within,
								legs.At(j),
								curve_etale_objects.PlaceChartRings.Read(x).At(c.TermAs[etaleChart]("u(j).source"))))
						c.Show(
							"so the lift of the leg carries it into L",
							reading[1].Rw(),
							reading[0].Rw(),
							BySets(values, firstChart, functions.NormalizeOnIn))
					})
				b.Otherwise(
					"at p + 1, τ(j) is the inclusion of L, the function field of W",
					func(c *Argument, beyond Fact) {
						reading := c.Conjuncts(
							c.Have(
								"V(j) is W and τ(j) the inclusion of its function field",
								"V(j) = W ∧ "+
									"τ(j) = normalize_on(etale_chart_field(«separableField», W), «separableField».zero, λx:A. x)",
								By(beyond, lifts, sources)),
							"V(j) is W",
							"τ(j) is the inclusion")
						firstChart := c.Have(
							"the first chart ring of W lies in its function field",
							"fst(W) ⊆ etale_chart_field(«separableField», W)",
							BySets(chart, curve_etale_objects.PlaceChartRings.Read(x).At(W)))
						c.Show(
							"so the inclusion carries it into L",
							reading[1].Rw(),
							reading[0].Rw(),
							chartParts[1].RwRev(),
							BySets(firstChart, functions.NormalizeOnIn))
					})
			}))
		inL := a.Have(
			"L is a subfield of the separable field holding the base's first chart",
			"subfield(«separableField», overlap_source(«fieldSite», y)) ∧ "+
				"«geometricChart0» ⊆ overlap_source(«fieldSite», y)",
			BySets(chart, curve_etale_objects.PlaceChartRings.Read(x).At(W)))
		subringL := a.Have(
			"so L is a subring of the separable field",
			"subring(field_ring(«separableField»), overlap_source(«fieldSite», y))",
			By(inL, curve_etale_objects.SeparableFieldOn.Read(x), field.SubfieldSubring))
		generators := a.Have(
			"the generators of the first chart ring of Z lie in L",
			"«geometricChart0» ∪ ⋃{image(τ(j), fst(V(j))):set(A) | j:num | j ≤ p + 1} ⊆ "+
				"overlap_source(«fieldSite», y)",
			BySets(images, inL))
		firstOfZ := a.Have(
			"so the first chart ring of Z, the ring they generate, lies in L",
			"fst(Z) ⊆ overlap_source(«fieldSite», y)",
			generated.Rw(),
			By(
				subringL,
				generators,
				algebraic_element.GeneratedSubringLeast.At(
					a.TermAs[RingOps[A]]("field_ring(«separableField»)"),
					chart0,
					a.TermAs[Set[A]]("⋃{image(τ(j), fst(V(j))):set(A) | j:num | j ≤ p + 1}"),
					L),
				pairs.Fst))
		lastLeg := a.Have(
			"at p + 1 the morphism from Z is the inclusion into W",
			"«inclusion»(Z, W) ∈ «etaleSite».morphisms",
			Derive(func(b *Argument) {
				atLast := b.Have(
					"V(p + 1) is W and τ(p + 1) the inclusion of its function field",
					"V(p + 1) = W ∧ "+
						"τ(p + 1) = normalize_on(etale_chart_field(«separableField», W), «separableField».zero, λx:A. x)",
					ByArith(lifts, sources))
				b.Show(
					"by the morphism from Z at p + 1",
					By(atLast, compositeParts[1].At(a.TermAs[Nat]("p + 1")), nat_order.LessEqRefl))
			}))
		inclusionRing := a.Have(
			"the inclusion is a ring homomorphism from the function field of W to that of Z",
			"ring_homomorphism(«functionRing»(W), "+
				"    «functionRing»(Z), "+
				"    normalize_on(etale_chart_field(«separableField», W), «separableField».zero, λx:A. x))",
			By(
				lastLeg,
				curve_etale_objects.EtaleCategoryMorphismIff.At(
					F, t, chart0, chart1, a.TermAs[etaleArrow]("«inclusion»(Z, W)")),
				curve_etale_objects.EtaleChartEmbeddingDef.At(
					F,
					chart0,
					chart1,
					Z,
					W,
					a.TermAs[Fun[A, A]](
						"normalize_on(etale_chart_field(«separableField», W), «separableField».zero, λx:A. x)"))))
		fieldOfZInL := a.Have(
			"the function field of Z lies in L, which holds its first chart ring",
			"etale_chart_field(«separableField», Z) ⊆ overlap_source(«fieldSite», y)",
			By(firstOfZ, compositeParts[0], inL, curve_etale_objects.EtaleChartFieldLeast.Read(x).At(Z, L)))
		holds := a.Have(
			"and holds L, the function field of W, which the inclusion carries into it",
			"etale_chart_field(«separableField», W) ⊆ etale_chart_field(«separableField», Z)",
			BySets(inclusionRing, ring_homomorphism.MapIn.Read(inclusionRing), functions.NormalizeOnIn))
		fieldOfZ := a.Have(
			"so Z has function field L",
			"etale_chart_field(«separableField», Z) = overlap_source(«fieldSite», y)",
			BySets(fieldOfZInL, chart, holds))
		legImages := a.Have(
			"below p, the image of the morphism from Z to V(j) is the j-th leg of y",
			"∀j:num. j ≤ p ⇒ «generic».map(mk_morphism(Z, V(j), τ(j))) = snd(snd(y, j))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				leg := b.TermAs[fieldArrow]("snd(snd(y, j))")
				fieldOfSource := b.TermAs[Set[A]]("etale_chart_field(«separableField», u(j).source)")
				reading := b.Conjuncts(
					GroupPremises(within, readings.At(j)),
					"V(j) is the source of the j-th member",
					"τ(j) is the lift of the j-th leg")
				b.Do(
					reading[1].Rw(),
					reading[0].Rw(),
					Simp(Fwd(EtaleGenericFibreDef), Fwd(field_etale_site.FieldEtaleMorphismDef)))
				legParts := b.Conjuncts(
					b.Have(
						"the leg starts at L, ends at the function field of the source of u(j), and is normalized off it",
						"snd(snd(y, j)).source = overlap_source(«fieldSite», y) ∧ "+
							"snd(snd(y, j)).target = etale_chart_field(«separableField», u(j).source) ∧ "+
							"normalize_on(snd(snd(y, j)).target, junk, snd(snd(y, j)).map) = snd(snd(y, j)).map",
						By(within, legs.At(j), field_etale_site.FieldEtaleArrowIff.At(ambient, G, leg))),
					"it starts at L",
					"it ends at the function field of the source of u(j)",
					"it is normalized off it")
				// The lift is cut off outside the function field to the zero of the separable
				// field, the curve's site's default; the image cuts it off again to junk,
				// the field's site's.
				twice := b.Have(
					"cutting the lift off once more gives back the map of the leg",
					"normalize_on(etale_chart_field(«separableField», u(j).source), "+
						"    junk, "+
						"    «lift»(snd(snd(y, j)), u(j).source)) = "+
						"snd(snd(y, j)).map",
					By(
						legParts[2],
						legParts[1],
						functions.NormalizeOnEqIff.At(
							fieldOfSource,
							b.TermAs[A]("junk"),
							b.TermAs[Fun[A, A]]("«lift»(snd(snd(y, j)), u(j).source)"),
							b.TermAs[Fun[A, A]]("snd(snd(y, j)).map")),
						At(
							functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
							fieldOfSource,
							b.TermAs[A]("«separableField».zero"),
							b.TermAs[Fun[A, A]]("snd(snd(y, j)).map"))))
				b.Show(
					"two triples with the same ends and the same map are one",
					twice.Rw(),
					By(legParts[0], legParts[1], fieldOfZ, category.MorphismTripleData.Ext))
			}))
		legFacts := a.Have(
			"below p, u(j) is a morphism into U and the morphism from Z to V(j) one into its source",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "u(j) ∈ «etaleSite».morphisms ∧ " +
					"«etaleSite».target(u(j)) = U ∧ " +
					"mk_morphism(Z, V(j), τ(j)) ∈ «etaleSite».morphisms ∧ " +
					"V(j) = u(j).source",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				bound := b.Have(
					"j is at most p + 1",
					"j ≤ p + 1",
					ByArith(within))
				b.Show(
					"by the members of S, the morphisms from Z and the reading of V",
					By(
						within,
						bound,
						members.At(j),
						inS.At(b.TermAs[etaleArrow]("u(j)")),
						readings.At(j),
						compositeParts[1].At(j)))
			}))
		composites := a.Have(
			"below p, the image of u(j) after the morphism from Z is the j-th composite of y",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "«generic».map(«etaleSite».compose(u(j), mk_morphism(Z, V(j), τ(j)))) = " +
					"«fieldSite».compose(fst(snd(y, j)), snd(snd(y, j)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				member := b.TermAs[etaleArrow]("u(j)")
				leg := b.TermAs[etaleArrow]("mk_morphism(Z, V(j), τ(j))")
				composable := b.Have(
					"the morphism from Z ends where u(j) starts",
					"u(j) ∈ «etaleSite».morphisms ∧ "+
						"mk_morphism(Z, V(j), τ(j)) ∈ «etaleSite».morphisms ∧ "+
						"«etaleSite».target(mk_morphism(Z, V(j), τ(j))) = «etaleSite».source(u(j))",
					By(
						within,
						legFacts.At(j),
						curve_etale_objects.EtaleCategoryOperations.At(F, t, chart0, chart1, leg, member, Z)))
				preserves := b.Have(
					"taking function fields keeps the composite",
					"«generic».map(«etaleSite».compose(u(j), mk_morphism(Z, V(j), τ(j)))) = "+
						"«fieldSite».compose(«generic».map(u(j)), «generic».map(mk_morphism(Z, V(j), τ(j))))",
					By(
						sitesParts[1],
						composable,
						category.FunctorPreservesComposite.At(curveSite, fieldSite, generic, leg, member)))
				imageParts := b.Conjuncts(
					b.Have(
						"the images are the j-th member and the j-th leg of y",
						"«generic».map(u(j)) = fst(snd(y, j)) ∧ «generic».map(mk_morphism(Z, V(j), τ(j))) = snd(snd(y, j))",
						By(within, members.At(j), legImages.At(j))),
					"the image of u(j) is the j-th member",
					"the image of the morphism from Z is the j-th leg")
				b.Do(imageParts[0].Rw(), imageParts[1].Rw())
				b.Show(
					"so the image of the composite is the composite of y",
					By(preserves))
			}))
		curveSiteCategory := a.Have(
			"the curve's site is a category",
			"category(«etaleSite»)",
			By(curve_etale_objects.EtaleSiteCategory.Read(x)))
		zeroBound := a.Have(
			"0 is at most p",
			"0 ≤ p",
			ByArith())
		compositeEnds := a.Have(
			"below p, each composite of u(j) with the morphism from Z is a morphism from Z to U",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "«etaleSite».compose(u(j), mk_morphism(Z, V(j), τ(j))) ∈ «etaleSite».morphisms ∧ " +
					"«etaleSite».source(«etaleSite».compose(u(j), mk_morphism(Z, V(j), τ(j)))) = Z ∧ " +
					"«etaleSite».target(«etaleSite».compose(u(j), mk_morphism(Z, V(j), τ(j)))) = U",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				member := b.TermAs[etaleArrow]("u(j)")
				leg := b.TermAs[etaleArrow]("mk_morphism(Z, V(j), τ(j))")
				facts := b.Have(
					"the morphism from Z ends where u(j) starts, and u(j) ends at U",
					"u(j) ∈ «etaleSite».morphisms ∧ "+
						"mk_morphism(Z, V(j), τ(j)) ∈ «etaleSite».morphisms ∧ "+
						"«etaleSite».target(mk_morphism(Z, V(j), τ(j))) = «etaleSite».source(u(j)) ∧ "+
						"«etaleSite».source(mk_morphism(Z, V(j), τ(j))) = Z ∧ "+
						"«etaleSite».target(u(j)) = U",
					By(
						within,
						legFacts.At(j),
						curve_etale_objects.EtaleCategoryOperations.At(F, t, chart0, chart1, leg, member, Z)))
				b.Show(
					"composable morphisms compose to a morphism",
					By(facts, At(category.CompositeMorphism.Read(curveSiteCategory), leg, member)))
			}))
		commonComposite := a.Have(
			"below p, the composites of the u(j) with the morphisms from Z agree, having one image",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "«etaleSite».compose(u(j), mk_morphism(Z, V(j), τ(j))) = " +
					"«etaleSite».compose(u(0), mk_morphism(Z, V(0), τ(0)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				fieldComposite := b.Have(
					"the composites of y agree",
					"«fieldSite».compose(fst(snd(y, j)), snd(snd(y, j))) = "+
						"«fieldSite».compose(fst(snd(y, 0)), snd(snd(y, 0)))",
					By(within, tuple, cech_complex.InOverlapTuples.At(fieldSite, image, p, y)))
				sameImage := b.Have(
					"so the two composites have one image",
					"«generic».map(«etaleSite».compose(u(j), mk_morphism(Z, V(j), τ(j)))) = "+
						"«generic».map(«etaleSite».compose(u(0), mk_morphism(Z, V(0), τ(0))))",
					By(within, zeroBound, composites.At(j), composites.At(a.TermAs[Nat]("0")), fieldComposite))
				b.Show(
					"two parallel morphisms with one image are one",
					By(
						within,
						zeroBound,
						compositeEnds.At(j),
						compositeEnds.At(a.TermAs[Nat]("0")),
						sameImage,
						b.Unfolded(sitesParts[2], category.FaithfulFunctorDef).At(
							b.TermAs[etaleArrow]("«etaleSite».compose(u(j), mk_morphism(Z, V(j), τ(j)))"),
							b.TermAs[etaleArrow]("«etaleSite».compose(u(0), mk_morphism(Z, V(0), τ(0)))"))))
			}))
		c, entries := a.LetAs[etaleOverlap](
			"c", "(p, λj:num. COND(j ≤ p, (u(j), mk_morphism(Z, V(j), τ(j))), junk))")
		degree := a.Have(
			"c has degree p",
			"fst(c) = p",
			By(entries, pairs.Fst))
		upTo := a.Have(
			"up to p, its j-th entry is u(j) with the morphism from Z",
			"∀j:num. j ≤ p ⇒ snd(c, j) = (u(j), mk_morphism(Z, V(j), τ(j)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				within := b.Assume()
				b.Show(
					"by the definition of c",
					entries.Rw(),
					By(within, pairs.Snd))
			}))
		tail := a.Have(
			"past p it is junk",
			"∀j:num. p < j ⇒ snd(c, j) = junk",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				beyond := b.Assume()
				b.Show(
					"by the definition of c",
					entries.Rw(),
					ByArith(beyond, pairs.Snd))
			}))
		projections := a.Have(
			"up to p, the member of the j-th entry of c is u(j) and its leg the morphism from Z to V(j)",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "fst(snd(c, j)) = u(j) ∧ " +
					"snd(snd(c, j)) = mk_morphism(Z, V(j), τ(j)) ∧ " +
					"«etaleSite».source(mk_morphism(Z, V(j), τ(j))) = Z ∧ " +
					"«etaleSite».target(mk_morphism(Z, V(j), τ(j))) = «etaleSite».source(u(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				b.Show(
					"by the entries of c",
					By(
						within,
						upTo.At(j),
						legFacts.At(j),
						pairs.Fst,
						pairs.Snd,
						curve_etale_objects.EtaleCategoryOperations.At(
							F,
							t,
							chart0,
							chart1,
							b.TermAs[etaleArrow]("mk_morphism(Z, V(j), τ(j))"),
							b.TermAs[etaleArrow]("u(j)"),
							Z)))
			}))
		conditions := a.Have(
			"up to p, the entries of c meet the conditions of a tuple of S",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "fst(snd(c, j)) ∈ S ∧ " +
					"snd(snd(c, j)) ∈ «etaleSite».morphisms ∧ " +
					"«etaleSite».target(snd(snd(c, j))) = «etaleSite».source(fst(snd(c, j))) ∧ " +
					"«etaleSite».source(snd(snd(c, j))) = «etaleSite».source(snd(snd(c, 0))) ∧ " +
					"«etaleSite».compose(fst(snd(c, j)), snd(snd(c, j))) = " +
					"«etaleSite».compose(fst(snd(c, 0)), snd(snd(c, 0)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				zero := b.TermAs[Nat]("0")
				readEntries := b.Conjuncts(
					b.Have(
						"the j-th and the first entries of c",
						"fst(snd(c, j)) = u(j) ∧ "+
							"snd(snd(c, j)) = mk_morphism(Z, V(j), τ(j)) ∧ "+
							"fst(snd(c, 0)) = u(0) ∧ "+
							"snd(snd(c, 0)) = mk_morphism(Z, V(0), τ(0))",
						By(within, zeroBound, projections.At(j), projections.At(zero))),
					"the j-th member",
					"the j-th leg",
					"the first member",
					"the first leg")
				b.Do(readEntries[0].Rw(), readEntries[2].Rw(), readEntries[1].Rw(), readEntries[3].Rw())
				b.Show(
					"by the members of S, the morphisms from Z and their common composite",
					By(
						within,
						zeroBound,
						members.At(j),
						legFacts.At(j),
						projections.At(j),
						projections.At(zero),
						commonComposite.At(j)))
			}))
		isTuple := a.Have(
			"so c is a tuple of S of degree p",
			"c ∈ overlap_tuples(«etaleSite», S, p)",
			By(tail, conditions, degree, cech_complex.InOverlapTuples.At(curveSite, S, p, c)))
		imageEntries := a.Have(
			"up to p, taking function fields carries the j-th entry of c to that of y",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "«generic».map(fst(snd(c, j))) = fst(snd(y, j)) ∧ " +
					"«generic».map(snd(snd(c, j))) = snd(snd(y, j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				readEntries := b.Conjuncts(
					b.Have(
						"the j-th entry of c and the images of its member and leg",
						"fst(snd(c, j)) = u(j) ∧ "+
							"snd(snd(c, j)) = mk_morphism(Z, V(j), τ(j)) ∧ "+
							"«generic».map(u(j)) = fst(snd(y, j)) ∧ "+
							"«generic».map(mk_morphism(Z, V(j), τ(j))) = snd(snd(y, j))",
						By(within, projections.At(j), members.At(j), legImages.At(j))),
					"its member is u(j)",
					"its leg is the morphism from Z",
					"the image of u(j) is the j-th member of y",
					"the image of the morphism from Z is the j-th leg of y")
				b.Do(readEntries[0].Rw(), readEntries[1].Rw())
				b.Show(
					"by the images",
					By(readEntries[2], readEntries[3]))
			}))
		a.Take(c)
		a.Show(
			"c is a tuple of S with members u(j), and its image is y, entry by entry",
			By(
				imageEntries,
				projections,
				tuple,
				isTuple,
				degree,
				At(
					cech_complex.OverlapImageByEntries.Inst(
						TypeBinder.BindA[etaleChart](),
						TypeBinder.BindB[Set[A]](),
						TypeBinder.BindM[etaleArrow](),
						TypeBinder.BindN[fieldArrow]()),
					fieldSite,
					generic,
					image,
					p,
					c,
					y)))
	}),
})}
