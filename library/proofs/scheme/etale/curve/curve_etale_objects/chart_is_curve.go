// chart_is_curve.go — an object of the étale site of the geometric curve is
// a regular curve over the closed constants, and a morphism of the site keeps
// its closed points and the orders there.

package curve_etale_objects

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/chart_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleChartIsCurve — An object of the étale site of the geometric curve is a regular curve: its function field is finite over the curve's, its chart rings have invertible ideals, it has infinitely many closed points, at each an order function with a uniformizer, and a nonzero function has finitely many zeros and poles and lies in both chart rings exactly when it has no pole. Its chart rings are a Dedekind pair over the closed constants whose closed points are its regular points (objectDedekindPair); there the order is a discrete valuation with a uniformizer, zeros and poles are finite and the charts are cut out by the orders (DedekindPairPoints), and the points are infinitely many (DedekindPairInfinitelyManyPoints).
var EtaleChartIsCurve = etaleChartIsCurveThm{family.Add(registry.ProofEntry{
	Name: "EtaleChartIsCurve",
	Key:  "prop_5b3e1624080bbf7",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
		},
		Conclusion: "subfield(X.ambient, «fieldOfU») ∧ " +
			"«geometricField» ⊆ «fieldOfU» ∧ " +
			"finite_extension(X.ambient, «geometricField», «fieldOfU») ∧ " +
			"(∀I:set(A). " +
			"    I ≠ {X.ambient.zero} ⇒ " +
			"    (ring_ideal(restrict_ring(field_ring(«separableField»), fst(U)), I) ⇒ " +
			"        invertible_fractional(field_ring(«separableField»), fst(U), I)) ∧ " +
			"    (ring_ideal(restrict_ring(field_ring(«separableField»), fst(snd(U))), I) ⇒ " +
			"        invertible_fractional(field_ring(«separableField»), fst(snd(U)), I))) ∧ " +
			"infinite(«pointsOfU») ∧ " +
			"(∀P:prod(set(A), set(A)). " +
			"    P ∈ «pointsOfU» ⇒ " +
			"    valuation_order(«functionRing»(U), «orderAt»(U, P)) ∧ " +
			"    (∃g:A. g ∈ «fieldOfU» ∧ g ≠ X.ambient.zero ∧ «orderAt»(U, P, g) = 1)) ∧ " +
			"(∀g:A. " +
			"    g ∈ «fieldOfU» ∧ g ≠ X.ambient.zero ⇒ " +
			"    finite({P:prod(set(A), set(A)) | P ∈ «pointsOfU» ∧ «orderAt»(U, P, g) ≠ 0}) ∧ " +
			"    (g ∈ fst(U) ∩ fst(snd(U)) ⇔ " +
			"        (∀P:prod(set(A), set(A)). P ∈ «pointsOfU» ⇒ 0 ≤ «orderAt»(U, P, g))))",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		object Fact,
	) {
		t := smooth_curve.ReadGeometricCurve(a, x).Coordinate
		site := a.TermAs[FieldOps[A]]("«separableField»")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		K := a.TermAs[Set[A]]("«fieldOfU»")
		first := a.TermAs[Set[A]]("fst(U)")
		second := a.TermAs[Set[A]]("fst(snd(U))")
		overlap := a.TermAs[Set[A]]("snd(snd(U))")
		base := a.Conjuncts(
			BaseChartsRegular.Read(x),
			"the closed constants are a subfield of the ambient field",
			"they are algebraically closed",
			"the first geometric chart holds them",
			"so does the second",
			"the first geometric chart is a Dedekind chart over them",
			"so is the second")
		functions := a.Conjuncts(
			GroupPremises(object, ObjectFunctionField.Read(x).At(U)),
			"the ambient field is a field",
			"U is a chart pair over the base",
			"its function field is a subfield")
		pair := a.Conjuncts(
			GroupPremises(object, objectDedekindPair.Read(x).At(U)),
			"the function field of U is a subfield of M",
			"it holds the geometric function field",
			"and is finite over it",
			"and over k(t)",
			"it is made of the fractions of the overlap ring",
			"the charts glue at t",
			"the first chart ring holds the first geometric chart",
			"the second holds the second",
			"the first chart ring holds the closed constants",
			"so does the second",
			"the first chart ring is a Dedekind chart over the closed constants",
			"so is the second",
			"the first chart ring is unramified over the first geometric chart",
			"the second over the second",
			"the first chart ring is of finite type over k[t]",
			"the closed points are the regular points of the pair")
		lineData := a.Conjuncts(
			baseOverLine.Read(x),
			"the geometric function field is a subfield of the ambient field",
			"made of the fractions of the first geometric chart",
			"the first geometric chart is a subring",
			"so is the second",
			"t is transcendental over the closed constants",
			"the polynomials in t lie in the first geometric chart",
			"which they generate with a finite set",
			"k(t) is a subfield of M",
			"inside the geometric function field",
			"which is finite over it")
		points := a.Conjuncts(
			GroupPremises(
				base[0],
				base[1],
				functions[2],
				pair[4],
				pair[5],
				pair[8],
				pair[9],
				pair[10],
				pair[11],
				regular_point.DedekindPairPoints.Read(functions[0]).At(constants, K, first, second, overlap, t)),
			"at each regular point the order is a discrete valuation with a uniformizer",
			"a nonzero function has finitely many zeros and poles, and is regular where it has no pole")
		infinitely := a.Have(
			"the pair has infinitely many regular points",
			"infinite({P:prod(set(A), set(A)) | "+
				"        biaffine_regular_point(«functionRing»(U), "+
				"            algebraic_elements(X.ambient, X.constants), "+
				"            fst(U), "+
				"            fst(snd(U)), "+
				"            snd(snd(U)), "+
				"            P)})",
			By(
				base[0],
				base[1],
				functions[2],
				pair[3],
				pair[4],
				pair[5],
				pair[8],
				pair[9],
				pair[10],
				pair[11],
				pair[14],
				lineData[4],
				regular_point.DedekindPairInfinitelyManyPoints.Read(functions[0]).At(
					constants, K, first, second, overlap, t)))
		closedPoints := a.Have(
			"so the closed points of U are the regular points of the pair",
			"«pointsOfU» = "+
				"{P:prod(set(A), set(A)) | "+
				"    biaffine_regular_point(«functionRing»(U), "+
				"        algebraic_elements(X.ambient, X.constants), "+
				"        fst(U), "+
				"        fst(snd(U)), "+
				"        snd(snd(U)), "+
				"        P)}",
			BySets(pair[15]))
		a.Show(
			"each part is a part of the Dedekind pair read at its closed points",
			closedPoints.Rw(),
			By(
				pair[0],
				pair[1],
				pair[2],
				pair[10],
				pair[11],
				chart_ideal.DedekindChartDef.At(site, constants, first),
				chart_ideal.DedekindChartDef.At(site, constants, second),
				infinitely,
				points[0],
				points[1]))
	}),
	Reading: "The object need not be a curve over a line in the corpus's sense, being an open piece " +
		"of a cover and not complete: its closed points are the regular points of a Dedekind pair. A " +
		"point that is not on a chart has the whole ring as its ideal there; its local ring is that of " +
		"the other chart. The integrality criterion reads every closed point, those of the second chart " +
		"alone included: the functions on the object are the common members of its two chart rings. The " +
		"order is taken on the function field of the object, and at zero it is not specified.",
})}

// EtaleMorphismKeepsOrders — A morphism of the étale site of the geometric curve into an object U sends the closed points of its source to closed points of U, keeping the order of every nonzero function of U; each closed point of U has finitely many closed points over it, and all but finitely many have one. The map of the morphism embeds the function field of U in that of its source over the geometric charts, carrying chart rings into chart rings; both objects are Dedekind pairs over the closed constants, unramified over the geometric charts, whose closed points are their regular points (objectDedekindPair), and the image of a closed point is the pair of the preimages of its ideals. So the image of a closed point is a closed point with the orders kept and the fibres finite (DedekindPairEmbedding), and the image is cofinite, the source being of finite type over k[t] with function field finite over k(t) (DedekindPairEmbeddingCofiniteImage).
var EtaleMorphismKeepsOrders = etaleMorphismKeepsOrdersThm{family.Add(registry.ProofEntry{
	Name: "EtaleMorphismKeepsOrders",
	Key:  "prop_2c64fb04dbcdd61d",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
		Hypotheses: []string{
			"f ∈ «etaleSite».morphisms",
			"f.target = U",
		},
		Conclusion: "(∀Q:prod(set(A), set(A)). " +
			"    Q ∈ etale_chart_points(«separableField», f.source) ⇒ " +
			"    etale_point_image(f, Q) ∈ «pointsOfU» ∧ " +
			"    (∀g:A. " +
			"        g ∈ «fieldOfU» ∧ g ≠ X.ambient.zero ⇒ " +
			"        «orderAt»(f.source, Q, f.map(g)) = «orderAt»(U, etale_point_image(f, Q), g))) ∧ " +
			"(∀P:prod(set(A), set(A)). " +
			"    P ∈ «pointsOfU» ⇒ " +
			"    finite({Q:prod(set(A), set(A)) | " +
			"            Q ∈ etale_chart_points(«separableField», f.source) ∧ " +
			"            etale_point_image(f, Q) = P})) ∧ " +
			"finite({P:prod(set(A), set(A)) | " +
			"        P ∈ «pointsOfU» ∧ " +
			"        ¬(∃Q:prod(set(A), set(A)). " +
			"                Q ∈ etale_chart_points(«separableField», f.source) ∧ " +
			"                etale_point_image(f, Q) = P)})",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		f *Expr[etaleArrow],
		arrow, target Fact,
	) {
		t := smooth_curve.ReadGeometricCurve(a, x).Coordinate
		site := a.TermAs[FieldOps[A]]("«separableField»")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		W := a.TermAs[etaleChart]("f.source")
		σ := a.TermAs[Fun[A, A]]("f.map")
		K := a.TermAs[Set[A]]("«fieldOfU»")
		M := a.TermAs[Set[A]]("etale_chart_field(«separableField», f.source)")
		A0 := a.TermAs[Set[A]]("fst(U)")
		A1 := a.TermAs[Set[A]]("fst(snd(U))")
		A01 := a.TermAs[Set[A]]("snd(snd(U))")
		B0 := a.TermAs[Set[A]]("fst(f.source)")
		B1 := a.TermAs[Set[A]]("fst(snd(f.source))")
		B01 := a.TermAs[Set[A]]("snd(snd(f.source))")
		ends := a.Conjuncts(
			a.Have(
				"the source and the target U of f are objects, and "+
					"its map embeds the function field of U in the source's",
				"f.source ∈ «etaleSite».objects ∧ "+
					"U ∈ «etaleSite».objects ∧ "+
					"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», f.source, U, f.map)",
				By(arrow, target, EtaleCategoryMorphismIff.At(site, t, chart0, chart1, f))),
			"the source is an object",
			"so is U",
			"the map of f is an embedding over the base")
		embedding := a.Conjuncts(
			a.Unfolded(ends[2], EtaleChartEmbeddingDef),
			"the map is zero off the function field of U",
			"it is a ring homomorphism of the function fields",
			"it fixes the geometric charts",
			"it carries the first chart ring of U into the source's",
			"and the second into the source's")
		base := a.Conjuncts(
			BaseChartsRegular.Read(x),
			"the closed constants are a subfield of the ambient field",
			"they are algebraically closed",
			"the first geometric chart holds them",
			"so does the second",
			"the first geometric chart is a Dedekind chart over them",
			"so is the second")
		lineData := a.Conjuncts(
			baseOverLine.Read(x),
			"the geometric function field is a subfield of the ambient field",
			"made of the fractions of the first geometric chart",
			"the first geometric chart is a subring",
			"so is the second",
			"t is transcendental over the closed constants",
			"the polynomials in t lie in the first geometric chart",
			"which they generate with a finite set",
			"k(t) is a subfield of M",
			"inside the geometric function field",
			"which is finite over it")
		fieldU := a.Conjuncts(
			GroupPremises(ends[1], ObjectFunctionField.Read(x).At(U)),
			"the ambient field is a field",
			"U is a chart pair over the base",
			"its function field is a subfield")
		fieldW := a.Conjuncts(
			GroupPremises(ends[0], ObjectFunctionField.Read(x).At(W)),
			"the ambient field is a field",
			"the source is a chart pair over the base",
			"its function field is a subfield")
		pairU := a.Conjuncts(
			GroupPremises(ends[1], objectDedekindPair.Read(x).At(U)),
			"the function field of U is a subfield of M",
			"it holds the geometric function field",
			"and is finite over it",
			"and over k(t)",
			"it is made of the fractions of the overlap ring of U",
			"the charts of U glue at t",
			"the first chart ring of U holds the first geometric chart",
			"the second holds the second",
			"the first chart ring of U holds the closed constants",
			"so does the second",
			"the first chart ring of U is a Dedekind chart over the closed constants",
			"so is the second",
			"the first chart ring of U is unramified over the first geometric chart",
			"the second over the second",
			"the first chart ring of U is of finite type over k[t]",
			"the closed points of U are the regular points of its pair")
		pairW := a.Conjuncts(
			GroupPremises(ends[0], objectDedekindPair.Read(x).At(W)),
			"the function field of the source is a subfield of M",
			"it holds the geometric function field",
			"and is finite over it",
			"and over k(t)",
			"it is made of the fractions of the overlap ring of the source",
			"the charts of the source glue at t",
			"the first chart ring of the source holds the first geometric chart",
			"the second holds the second",
			"the first chart ring of the source holds the closed constants",
			"so does the second",
			"the first chart ring of the source is a Dedekind chart over the closed constants",
			"so is the second",
			"the first chart ring of the source is unramified over the first geometric chart",
			"the second over the second",
			"the first chart ring of the source is of finite type over k[t]",
			"the closed points of the source are the regular points of its pair")
		baseCharts := a.Have(
			"the geometric charts lie in the chart rings of both ends",
			"«geometricChart0» ⊆ fst(U) ∩ fst(f.source) ∧ «geometricChart1» ⊆ fst(snd(U)) ∩ fst(snd(f.source))",
			BySets(pairU[6], pairU[7], pairW[6], pairW[7]))
		embedded := a.Conjuncts(
			GroupPremises(
				base[0],
				base[1],
				fieldU[2],
				pairU[4],
				pairU[5],
				pairU[8],
				pairU[9],
				pairU[10],
				pairU[11],
				fieldW[2],
				pairW[4],
				pairW[5],
				pairW[8],
				pairW[9],
				pairW[10],
				pairW[11],
				lineData[2],
				lineData[3],
				lineData[5],
				baseCharts,
				pairU[12],
				pairU[13],
				pairW[12],
				pairW[13],
				embedding[1],
				embedding[2],
				embedding[3],
				embedding[4],
				regular_point.DedekindPairEmbedding.Read(fieldU[0]).At(
					constants, chart0, chart1, K, A0, A1, A01, M, B0, B1, B01, t, σ)),
			"the preimages of the ideals of a regular point of the "+
				"source form a regular point of U, with the orders kept",
			"and each regular point of U has finitely many above it")
		cofinite := a.Have(
			"all but finitely many regular points of U are the preimages of one of the source",
			"finite({P:prod(set(A), set(A)) | "+
				"        biaffine_regular_point(«functionRing»(U), "+
				"            algebraic_elements(X.ambient, X.constants), "+
				"            fst(U), "+
				"            fst(snd(U)), "+
				"            snd(snd(U)), "+
				"            P) ∧ "+
				"        ¬(∃Q:prod(set(A), set(A)). "+
				"                biaffine_regular_point(«functionRing»(f.source), "+
				"                    algebraic_elements(X.ambient, X.constants), "+
				"                    fst(f.source), "+
				"                    fst(snd(f.source)), "+
				"                    snd(snd(f.source)), "+
				"                    Q) ∧ "+
				"                ({x:A | x ∈ fst(U) ∧ f.map(x) ∈ fst(Q)}, "+
				"                    {x:A | x ∈ fst(snd(U)) ∧ f.map(x) ∈ snd(Q)}) = "+
				"                P)})",
			By(
				base[0],
				base[1],
				fieldU[2],
				pairU[4],
				pairU[5],
				pairU[8],
				pairU[9],
				pairU[10],
				pairU[11],
				fieldW[2],
				pairW[4],
				pairW[5],
				pairW[8],
				pairW[9],
				pairW[10],
				pairW[11],
				lineData[2],
				lineData[3],
				lineData[5],
				baseCharts,
				pairU[12],
				pairU[13],
				pairW[12],
				pairW[13],
				embedding[1],
				embedding[2],
				embedding[3],
				embedding[4],
				pairW[14],
				pairW[3],
				regular_point.DedekindPairEmbeddingCofiniteImage.Read(fieldU[0]).At(
					constants, chart0, chart1, K, A0, A1, A01, M, B0, B1, B01, t, σ)))
		pointsU := a.Have(
			"the closed points of U are the regular points of its pair",
			"«pointsOfU» = "+
				"{P:prod(set(A), set(A)) | "+
				"    biaffine_regular_point(«functionRing»(U), "+
				"        algebraic_elements(X.ambient, X.constants), "+
				"        fst(U), "+
				"        fst(snd(U)), "+
				"        snd(snd(U)), "+
				"        P)}",
			BySets(pairU[15]))
		pointsW := a.Have(
			"so are those of the source",
			"etale_chart_points(«separableField», f.source) = "+
				"{Q:prod(set(A), set(A)) | "+
				"    biaffine_regular_point(«functionRing»(f.source), "+
				"        algebraic_elements(X.ambient, X.constants), "+
				"        fst(f.source), "+
				"        fst(snd(f.source)), "+
				"        snd(snd(f.source)), "+
				"        Q)}",
			BySets(pairW[15]))
		images := a.Have(
			"the image of a point along f is the pair of the preimages of its ideals",
			"etale_point_image(f) = "+
				"λQ:prod(set(A), set(A)). "+
				"    ({x:A | x ∈ fst(U) ∧ f.map(x) ∈ fst(Q)}, {x:A | x ∈ fst(snd(U)) ∧ f.map(x) ∈ snd(Q)})",
			Funext(),
			By(target, EtalePointImageDef))
		a.Show(
			"read at the closed points, these are the three claims",
			pointsU.Rw(),
			pointsW.Rw(),
			images.Rw(),
			SplitConjAll(
				Case(
					"the image of a closed point is a closed point, with the orders kept",
					By(embedded[0])),
				Case(
					"each closed point of U has finitely many above it",
					By(embedded[1])),
				Case(
					"all but finitely many have one",
					By(cofinite))))
	}),
})}
