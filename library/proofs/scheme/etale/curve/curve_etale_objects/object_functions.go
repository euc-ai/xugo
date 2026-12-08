// object_functions.go — an object of the site and its function field: its chart
// rings lie in the field and are regular, a morphism's map of function fields
// keeps inverses and units and is one-to-one, and a covering family is nonempty.

package curve_etale_objects

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FunctionMapKeepsInverses — The map of functions of a morphism carries a nonzero function to a nonzero function and its inverse to the inverse: the map keeps products and one, and the function times its inverse is one.
var FunctionMapKeepsInverses = functionMapKeepsInversesThm{family.Add(registry.ProofEntry{
	Name: "FunctionMapKeepsInverses",
	Key:  "prop_dcc35c98fd8096f7",
	Reading: "σ is the map of functions of a morphism from V to U, which goes from the " +
		"function field of U to that of V; the function field of U is asked to be a subfield, " +
		"which it is for an object of the site of a curve. In particular the map is injective there.",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀A₀ A₁:set(A). " +
			"∀V U:prod(set(A), prod(set(A), set(A))). " +
			"∀σ:(A → A). " +
			"∀x:A.",
		Hypotheses: []string{
			"etale_chart_embedding(F, A₀, A₁, V, U, σ)",
			"subfield(F, etale_chart_field(F, U))",
			"x ∈ etale_chart_field(F, U)",
			"x ≠ F.zero",
		},
		Conclusion: "σ(x) ∈ etale_chart_field(F, V) ∧ σ(x) ≠ F.zero ∧ σ(F.inv(x)) = F.inv(σ(x))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			A0, A1 *Expr[Set[A]],
			V, U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
			σ *Arrow[A, A],
			x *Expr[A],
			given Fact,
		) {
			facts := a.Conjuncts(
				given,
				"the map of functions of a morphism",
				"the function field of the target is a field",
				"a function of the target",
				"not zero")
			function, nonzero := facts[2], facts[3]
			embedding := a.Conjuncts(
				a.Unfolded(facts[0], EtaleChartEmbeddingDef),
				"zero off the function field",
				"a ring homomorphism of function fields",
				"the base is fixed",
				"the first chart ring",
				"the second chart ring")
			ringMap := a.Conjuncts(
				a.Unfolded(embedding[1], ring_homomorphism.RingHomomorphism),
				"the ring of the target",
				"the ring of the source",
				"functions go to functions",
				"sums",
				"products",
				"one")
			subfield := a.Conjuncts(
				a.Unfolded(facts[1], field.SubfieldDef),
				"inside the field",
				"zero",
				"one",
				"sums",
				"negatives",
				"products",
				"inverses")
			sourceField := a.Have(
				"the function field of the source lies in the field",
				"etale_chart_field(F, V) ⊆ F.carrier",
				Simp(Fwd(EtaleChartFieldDef), Fwd(subring_localization.SubringLocalizationDef)),
				BySets())
			inverse := a.Have(
				"the inverse is a function of the target",
				"F.inv(x) ∈ etale_chart_field(F, U)",
				By(function, subfield[6].At(x)))
			members := a.Have(
				"the function, its inverse and their images lie in the field",
				"x ∈ F.carrier ∧ "+
					"F.inv(x) ∈ F.carrier ∧ "+
					"σ(x) ∈ F.carrier ∧ "+
					"σ(F.inv(x)) ∈ F.carrier ∧ "+
					"σ(x) ∈ etale_chart_field(F, V)",
				BySets(function, inverse, subfield[0], sourceField, ringMap[2]))
			product := a.Have(
				"a nonzero function times its inverse is one",
				"x * F.inv(x) = F.one",
				ByArith(F, members, nonzero))
			image := a.Have(
				"the map keeps products and one",
				"σ(x) * σ(F.inv(x)) = F.one",
				By(function, inverse, product, ringMap[5], ringMap[4].At(x, a.TermAs[A]("F.inv(x)"))))
			a.Show(
				"a factor of one is not zero, and its inverse is the other factor",
				ByArith(
					members,
					image,
					field.InvRightUniqueOn.Read(F).AsFact().At(a.TermAs[A]("σ(x)"), a.TermAs[A]("σ(F.inv(x))"))))
		}),
})}

// FunctionMapKeepsUnits — The map of functions of a morphism carries a unit of the functions regular on the target to a unit of the functions regular on the source: it maps each chart ring into the matching chart ring and keeps products and one.
var FunctionMapKeepsUnits = functionMapKeepsUnitsThm{family.Add(registry.ProofEntry{
	Name: "FunctionMapKeepsUnits",
	Key:  "prop_fbb1cd5d7657f7f4",
	Reading: "σ is the map of functions of a morphism from V to U. The functions regular " +
		"on an object are the common members of its two chart rings, asked here to lie in " +
		"the function field of U, where σ is a ring homomorphism. Nothing is asked of F.",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀A₀ A₁:set(A). " +
			"∀V U:prod(set(A), prod(set(A), set(A))). " +
			"∀σ:(A → A). " +
			"∀u:A.",
		Hypotheses: []string{
			"etale_chart_embedding(F, A₀, A₁, V, U, σ)",
			"fst(U) ∩ fst(snd(U)) ⊆ etale_chart_field(F, U)",
			"ring_unit(restrict_ring(field_ring(F), fst(U) ∩ fst(snd(U))), u)",
		},
		Conclusion: "ring_unit(restrict_ring(field_ring(F), fst(V) ∩ fst(snd(V))), σ(u))",
	},
		func(
			a *Argument,
			F *Expr[FieldOps[A]],
			A0, A1 *Expr[Set[A]],
			V, U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
			σ *Arrow[A, A],
			u *Expr[A],
			given Fact,
		) {
			facts := a.Conjuncts(
				given,
				"the map of functions of a morphism",
				"regular functions lie in the function field",
				"a unit of the regular functions")
			embedding := a.Conjuncts(
				a.Unfolded(facts[0], EtaleChartEmbeddingDef),
				"zero off the function field",
				"a ring homomorphism of function fields",
				"the base is fixed",
				"the first chart ring",
				"the second chart ring")
			ringMap := a.Conjuncts(
				a.Unfolded(embedding[1], ring_homomorphism.RingHomomorphism),
				"the ring of the target",
				"the ring of the source",
				"functions go to functions",
				"sums",
				"products",
				"one")
			unit := a.Conjuncts(
				a.Unfolded(facts[2], ring_ideal.RingUnitDef),
				"a regular function",
				"with a regular inverse")
			v, inverse := a.UnpackAs[A](unit[1], "v")
			images := a.Have(
				"the images of the unit and of its inverse are regular on the source",
				"σ(u) ∈ fst(V) ∩ fst(snd(V)) ∧ σ(v) ∈ fst(V) ∩ fst(snd(V))",
				BySets(unit[0], inverse, embedding[3], embedding[4]))
			product := a.Have(
				"the map keeps products and one",
				"σ(u) * σ(v) = F.one",
				BySets(unit[0], inverse, facts[1], ringMap[5], ringMap[4].At(u, v)))
			a.Show(
				"the image of the inverse is an inverse of the image",
				Simp(Fwd(ring_ideal.RingUnitDef)),
				BySets(images, product))
		}),
})}

// ObjectFunctionField — The ambient field of the étale site of the geometric curve is a field, an object of the site is a pair of charts over the base, and its function field is a subfield of the ambient field.
var ObjectFunctionField = objectFunctionFieldThm{family.Add(registry.ProofEntry{
	Name: "ObjectFunctionField",
	Key:  "prop_d85367e564eb5cd6",
	Reading: "The ambient field is the separable closure of the geometric function " +
		"field in M, with the operations of M. The three facts are what the statements " +
		"about one field and one triple of rings ask of an object of the site of the curve.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
		},
		Conclusion: "field_on(«separableField») ∧ " +
			"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U) ∧ " +
			"subfield(«separableField», etale_chart_field(«separableField», U))",
	},
		func(
			a *Argument,
			x Fact,
			U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
			given Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			F := a.TermAs[FieldOps[A]]("«separableField»")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			ambient := a.Have(
				"the ambient field is a field",
				"field_on(«separableField»)",
				By(SeparableFieldOn.Read(x)))
			chart := a.Have(
				"an object is a pair of charts over the base",
				"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U)",
				By(given, EtaleCategoryObjectIff.At(F, curveX.Coordinate, chart0, chart1, U)))
			functions := a.Have(
				"its function field, the fractions of its overlap ring, is a subfield",
				"subfield(«separableField», etale_chart_field(«separableField», U))",
				By(
					chart,
					EtaleChartPairRings.Read(ambient).At(curveX.Coordinate, chart0, chart1, U),
					ChartFieldSubfield.Read(ambient).At(U)))
			a.Show(
				"the three facts",
				By(ambient, chart, functions))
		}),
})}

// FunctionMapInjective — The map of functions of a morphism is injective on the function field of its target: the difference of two functions with one image goes to zero, and the map keeps nonzero functions.
var FunctionMapInjective = functionMapInjectiveThm{family.Add(registry.ProofEntry{
	Name: "FunctionMapInjective",
	Key:  "prop_4d11c6945bbc2ef1",
	Reading: "σ is the map of functions of a morphism from V to U, a ring " +
		"homomorphism from the function field of U, which is asked to be a subfield. " +
		"Off that field σ is zero, so it is not injective on the whole type.",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀A₀ A₁:set(A). ∀V U:prod(set(A), prod(set(A), set(A))). ∀σ:(A → A).",
		Hypotheses: []string{
			"etale_chart_embedding(F, A₀, A₁, V, U, σ)",
			"subfield(F, etale_chart_field(F, U))",
		},
		Conclusion: "injective_on(etale_chart_field(F, U), σ)",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			A0, A1 *Expr[Set[A]],
			V, U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
			σ *Arrow[A, A],
			given Fact,
		) {
			facts := a.Conjuncts(
				given,
				"the map of functions of a morphism",
				"the function field of the target is a field")
			ringMap := a.Unfolded(
				a.Unfolded(facts[0], EtaleChartEmbeddingDef),
				ring_homomorphism.RingHomomorphism)
			subfield := a.Conjuncts(
				a.Unfolded(facts[1], field.SubfieldDef),
				"inside the field",
				"zero",
				"one",
				"sums",
				"negatives",
				"products",
				"inverses")
			sourceField := a.Have(
				"the function field of the source lies in the field",
				"etale_chart_field(F, V) ⊆ F.carrier",
				Simp(Fwd(EtaleChartFieldDef), Fwd(subring_localization.SubringLocalizationDef)),
				BySets())
			a.Show(
				"two functions with one image are equal",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					same := b.Assume()
					difference := b.Have(
						"their difference is a function of the target",
						"x + -y ∈ etale_chart_field(F, U)",
						By(same, subfield[4].At(y), subfield[3].At(x, b.TermAs[A]("-y"))))
					members := b.Have(
						"the two functions, their difference and the three images lie in the field",
						"x ∈ F.carrier ∧ "+
							"y ∈ F.carrier ∧ "+
							"x + -y ∈ F.carrier ∧ "+
							"σ(x) ∈ F.carrier ∧ "+
							"σ(y) ∈ F.carrier ∧ "+
							"σ(x + -y) ∈ F.carrier",
						BySets(same, difference, subfield[0], sourceField, ringMap))
					sum := b.Have(
						"the map keeps the sum of the second function and the difference",
						"σ(y + (x + -y)) = σ(y) + σ(x + -y)",
						BySets(same, difference, ringMap))
					back := b.Have(
						"that sum is the first function",
						"y + (x + -y) = x",
						ByArith(F, members))
					split := b.Have(
						"the image of the first is the image of the second plus that of the difference",
						"σ(x) = σ(y) + σ(x + -y)",
						By(sum, back))
					vanishes := b.Have(
						"the difference goes to zero",
						"σ(x + -y) = F.zero",
						ByArith(F, members, same, split))
					zero := b.Have(
						"the map keeps nonzero functions, so the difference is zero",
						"x + -y = F.zero",
						By(
							F,
							facts[0],
							facts[1],
							difference,
							vanishes,
							FunctionMapKeepsInverses.At(b.TermAs[FieldOps[A]]("F"), A0, A1, V, U, σ, b.TermAs[A]("x + -y"))))
					b.Show(
						"functions with difference zero are equal",
						ByArith(F, members, zero))
				}))
		}),
})}

// CoveringFamilyNonempty — A covering family of an object of the étale site of the geometric curve has a member, a morphism into the object: the object has closed points, and the family is onto on them.
var CoveringFamilyNonempty = coveringFamilyNonemptyThm{family.Add(registry.ProofEntry{
	Name: "CoveringFamilyNonempty",
	Key:  "prop_70915541715990b",
	Reading: "The empty family covers exactly the objects with no closed point, and " +
		"an object of the site of a curve has infinitely many. This is why a presheaf " +
		"that depends on an object only through its function field can be a sheaf.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"S ∈ «etaleCovers»(U)",
		},
		Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"    f ∈ S ∧ f ∈ «etaleSite».morphisms ∧ f.target = U",
	},
		func(
			a *Argument,
			x Fact,
			U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
			S Term,
			given Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M := curveX.Ambient
			facts := a.Conjuncts(
				given,
				"an object of the site",
				"a covering family of it")
			points := a.Have(
				"an object has infinitely many closed points",
				"infinite(etale_chart_points(«separableField», U))",
				By(M, facts[0], EtaleChartIsCurve.Read(x).At(U)))
			P, point := a.Obtain(
				"an infinite set has a member",
				"∃P:prod(set(A), set(A)). P ∈ etale_chart_points(«separableField», U)",
				BySets(points, finite_set.InfiniteDef, finite_set.FiniteRules))
			cover := a.Conjuncts(
				a.Unfolded(facts[1], CurveEtaleCoverageDef),
				"a finite family",
				"of morphisms into the object",
				"onto on closed points")
			f, _, above := a.Unpack2(GroupPremises(point, cover[2].At(P)), "f", "Q")
			a.Show(
				"the member that reaches the point",
				Witness(f),
				BySets(above, cover[1].At(f)))
		}),
})}

// EtaleObjectRingsInField — the chart rings and the function field of an
// object of the étale site of the geometric curve lie in the separable
// closure, the ambient field of the site: the overlap ring of an object lies
// there, its charts are subrings of it, and its function field is made of
// fractions in the ambient field.
var EtaleObjectRingsInField = etaleObjectRingsInFieldThm{family.Add(registry.ProofEntry{
	Name: "EtaleObjectRingsInField",
	Key:  "prop_7ae311b5dfce629d",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{"U ∈ «etaleSite».objects"},
		Conclusion: "fst(U) ⊆ separable_closure(X.ambient, «geometricField») ∧ " +
			"fst(snd(U)) ⊆ separable_closure(X.ambient, «geometricField») ∧ " +
			"etale_chart_field(«separableField», U) ⊆ separable_closure(X.ambient, «geometricField»)",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		object Fact,
	) {
		pair := a.Simplified(
			object,
			Fwd(CurveEtaleCategoryDef),
			Fwd(category.CategoryFromHomDef),
			Fwd(EtaleChartPairDef))
		overlapRing := a.TermAs[module_record.RingOps[A]](
			"restrict_ring(field_ring(«separableField»), snd(snd(U)))")
		charts := a.Have(
			"its charts are subrings of its overlap ring",
			"subring(restrict_ring(field_ring(«separableField»), snd(snd(U))), fst(U)) ∧ "+
				"subring(restrict_ring(field_ring(«separableField»), snd(snd(U))), fst(snd(U)))",
			By(pair, lattice_pair.BiaffineDef))
		inOverlap := a.Have(
			"so they lie in the overlap ring",
			"fst(U) ⊆ snd(snd(U)) ∧ fst(snd(U)) ⊆ snd(snd(U))",
			By(
				charts,
				module_record.RestrictRingDef,
				comm_ring.SubringSubset.At(overlapRing, a.TermAs[Set[A]]("fst(U)")),
				comm_ring.SubringSubset.At(overlapRing, a.TermAs[Set[A]]("fst(snd(U))"))))
		overlap := a.Have(
			"the overlap ring lies in the ambient field",
			"snd(snd(U)) ⊆ separable_closure(X.ambient, «geometricField»)",
			By(pair, field.RestrictFieldDef))
		fractions := a.Have(
			"the function field is made of members of the ambient field",
			"etale_chart_field(«separableField», U) ⊆ separable_closure(X.ambient, «geometricField»)",
			Simp(
				Fwd(EtaleChartFieldDef),
				Fwd(subring_localization.SubringLocalizationDef),
				Fwd(field.FieldRingDef),
				Fwd(field.RestrictFieldDef)),
			BySets())
		a.Show(
			"the charts and the function field lie in the ambient field",
			BySets(inOverlap, overlap, fractions))
	}),
})}

// ChartRegularRing — The functions regular on an object of the étale site, the common members of its two chart rings, are a subring of the ambient field and lie in the function field of the object: each chart ring is a subring of the overlap ring, and a member of the overlap ring is itself over one.
var ChartRegularRing = chartRegularRingThm{family.Add(registry.ProofEntry{
	Name: "ChartRegularRing",
	Key:  "prop_f729fabb9c839d1c",
	Reading: "The statement is about one triple of rings over any base " +
		"(t, A₀, A₁) in any field; the towers over the base are not read. The " +
		"function field is the fractions of the overlap ring inside the field.",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_on(A). ∀t:A. ∀A₀ A₁:set(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{"etale_chart_pair(F, t, A₀, A₁, U)"},
		Conclusion: "subring(field_ring(F), fst(U) ∩ fst(snd(U))) ∧ " +
			"fst(U) ∩ fst(snd(U)) ⊆ etale_chart_field(F, U)",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1 *Expr[Set[A]],
			U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
			chart Fact,
		) {
			pair := a.Conjuncts(
				a.Unfolded(chart, EtaleChartPairDef),
				"the overlap ring lies in the field",
				"the charts glue along the parameter",
				"the first tower",
				"the second tower")
			rings := a.Conjuncts(
				a.Unfolded(pair[1], lattice_pair.BiaffineDef),
				"the overlap ring",
				"the first chart ring",
				"the second chart ring",
				"the parameter",
				"its inverse",
				"their product",
				"the first localization",
				"the second localization")
			first := a.Conjuncts(
				a.Unfolded(rings[1], comm_ring.SubringDef),
				"inside the overlap ring",
				"zero",
				"one",
				"sums",
				"negatives",
				"products")
			second := a.Conjuncts(
				a.Unfolded(rings[2], comm_ring.SubringDef),
				"inside the overlap ring",
				"zero",
				"one",
				"sums",
				"negatives",
				"products")
			common := a.Have(
				"the common members of two subrings of the overlap ring are a subring of the field",
				"subring(field_ring(F), fst(U) ∩ fst(snd(U)))",
				Unfold(comm_ring.SubringDef),
				BySets(
					first[0],
					first[1],
					first[2],
					first[3],
					first[4],
					first[5],
					second[1],
					second[2],
					second[3],
					second[4],
					second[5],
					pair[0]))
			fractions := a.Have(
				"a regular function is a fraction of the overlap ring",
				"fst(U) ∩ fst(snd(U)) ⊆ etale_chart_field(F, U)",
				Simp(
					Fwd(set_basic.SubsetDef),
					Fwd(EtaleChartFieldDef),
					Fwd(subring_localization.SubringLocalizationDef)),
				Derive(func(b *Argument) {
					b.Fix("x")
					regular := b.Assume()
					member := b.Have(
						"a regular function lies in the field",
						"x ∈ F.carrier",
						BySets(regular, first[0], pair[0]))
					overOne := b.Have(
						"it is itself over one, and one is not zero",
						"x * F.one = x ∧ F.one ≠ F.zero",
						ByArith(F, member))
					b.Show(
						"numerator the function and denominator one, both in the overlap ring",
						BySets(regular, first[0], first[2], member, overOne))
				}))
			a.Show(
				"a subring inside the function field",
				By(common, fractions))
		}),
})}
