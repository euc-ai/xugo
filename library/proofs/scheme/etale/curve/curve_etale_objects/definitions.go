// definitions.go — the étale site of a curve held by two charts inside a
// field: its objects, triples of subrings each a tower of standard étale
// extensions of a chart; its morphisms, embeddings of function fields
// over the base; its covering families, finite and onto on closed points;
// and its geometric points, given by valuation rings of the ambient field.

package curve_etale_objects

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleChartFieldDef — The function field of a triple of rings: the fractions of its third ring inside the ambient field.
var EtaleChartFieldDef = etaleChartFieldDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleChartFieldDef",
	Key:   "prop_ef877e0be8822282",
	Const: "etale_chart_field",
	Type:  "field_ops(A) → prod(set(A), prod(set(A), set(A))) → set(A)",
	Equations: []string{
		"∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). " +
			"    etale_chart_field(F, U) = subring_localization(field_ring(F), snd(snd(U)), {F.zero})",
	},
	Reading: "A triple (B₀, B₁, B₀₁) holds the rings of the two charts and of " +
		"their overlap. The overlap ring contains the other two, so its fractions are " +
		"the fractions of each: the members a/b of F with a and b in B₀₁ and b nonzero. " +
		"For the triple of a curve's own charts it is the function field of the curve.",
})}

// EtaleChartPairDef — An object of the étale site over a base (t, A₀, A₁): a biaffine triple whose chart rings are towers of standard étale extensions of the base's.
var EtaleChartPairDef = etaleChartPairDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleChartPairDef",
	Key:   "prop_4499ee9574eff48a",
	Const: "etale_chart_pair",
	Type:  "field_ops(A) → A → set(A) → set(A) → prod(set(A), prod(set(A), set(A))) → bool",
	Equations: []string{
		"∀F:field_ops(A). ∀t:A. ∀A₀ A₁:set(A). ∀U:prod(set(A), prod(set(A), set(A))). " +
			"    etale_chart_pair(F, t, A₀, A₁, U) ⇔ " +
			"    snd(snd(U)) ⊆ F.carrier ∧ " +
			"    biaffine(restrict_ring(field_ring(F), snd(snd(U))), fst(U), fst(snd(U)), t, F.inv(t)) ∧ " +
			"    standard_etale_tower(F, A₀, fst(U)) ∧ " +
			"    standard_etale_tower(F, A₁, fst(snd(U)))",
	},
	Reading: "The triple glues, by the base's own parameter t, the part of an étale " +
		"scheme over the first chart of the base to its part over the second: its overlap ring " +
		"is its first ring with t inverted and its second with 1/t inverted. An object that " +
		"lies over the first chart alone has its second ring equal to its overlap ring. Every " +
		"ring is a subring of the one field F, so an object is connected and two objects with " +
		"the same rings are the same object. The base's overlap ring is not an argument: the " +
		"triple of the base's three rings is an object exactly when the base is biaffine at t. " +
		"The towers make the objects a basis of the étale schemes over the base, not all of them.",
})}

// EtaleChartEmbeddingDef — The map of functions of a morphism from V to U: an embedding of the function field of U in that of V over the base, carrying each chart ring of U into V's.
var EtaleChartEmbeddingDef = etaleChartEmbeddingDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleChartEmbeddingDef",
	Key:   "prop_c1db872ef03901c7",
	Const: "etale_chart_embedding",
	Type: "field_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"prod(set(A), prod(set(A), set(A))) → " +
		"prod(set(A), prod(set(A), set(A))) → " +
		"(A → A) → " +
		"bool",
	Equations: []string{
		"∀F:field_ops(A). ∀A₀ A₁:set(A). ∀V U:prod(set(A), prod(set(A), set(A))). ∀σ:(A → A). " +
			"    etale_chart_embedding(F, A₀, A₁, V, U, σ) ⇔ " +
			"    σ = normalize_on(etale_chart_field(F, U), F.zero, σ) ∧ " +
			"    ring_homomorphism(restrict_ring(field_ring(F), etale_chart_field(F, U)), " +
			"        restrict_ring(field_ring(F), etale_chart_field(F, V)), " +
			"        σ) ∧ " +
			"    (∀x:A. x ∈ A₀ ∪ A₁ ⇒ σ(x) = x) ∧ " +
			"    image(σ, fst(U)) ⊆ fst(V) ∧ " +
			"    image(σ, fst(snd(U))) ⊆ fst(snd(V))",
	},
	Deps: []registry.EntryLike{EtaleChartFieldDef},
	Reading: "A morphism of schemes from V to U over the base is its map of functions, which " +
		"goes from U to V; it need not be an inclusion, a cover having automorphisms. The map is " +
		"zero off the function field of U, so two morphisms are equal when their maps are equal as " +
		"functions on the type. A ring homomorphism between fields is injective. The overlap ring " +
		"of U goes into that of V because it is the first ring with t inverted and t is fixed.",
})}

// EtaleChartPointsDef — The closed points of a triple of rings, as pairs of chart ideals.
var EtaleChartPointsDef = etaleChartPointsDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleChartPointsDef",
	Key:   "prop_38c7d2e845c77d70",
	Const: "etale_chart_points",
	Type:  "field_ops(A) → prod(set(A), prod(set(A), set(A))) → set(prod(set(A), set(A)))",
	Equations: []string{
		"∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). " +
			"    etale_chart_points(F, U) = " +
			"    {P:prod(set(A), set(A)) | " +
			"        curve_closed_point(field_ring(F), fst(U), fst(snd(U)), snd(snd(U)), P)}",
	},
	Reading: "A closed point is a pair of a maximal ideal of each chart ring, or the whole " +
		"ring on a chart the point is not on, not both whole, generating one ideal of the overlap " +
		"ring: curve_closed_point read at the triple. Only the ring operations of F are read.",
})}

// EtalePointImageDef — The image of a closed point under a morphism: the pair of the preimages of its two ideals.
var EtalePointImageDef = etalePointImageDefThm{family.Define(registry.DefEntry{
	Name:  "EtalePointImageDef",
	Key:   "prop_4e915678308fc2a3",
	Const: "etale_point_image",
	Type: "morphism_triple(prod(set(A), prod(set(A), set(A))), A → A) → " +
		"prod(set(A), set(A)) → " +
		"prod(set(A), set(A))",
	Equations: []string{
		"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀Q:prod(set(A), set(A)). " +
			"    etale_point_image(f, Q) = " +
			"    ({x:A | x ∈ fst(f.target) ∧ f.map(x) ∈ fst(Q)}, " +
			"        {x:A | x ∈ fst(snd(f.target)) ∧ f.map(x) ∈ snd(Q)})",
	},
	Reading: "Q is a point of the source and the value a pair of ideals of " +
		"the target's chart rings. A point not on a chart, whose ideal there is the " +
		"whole ring, goes to a point not on that chart. That the value is a closed " +
		"point of the target is a theorem about curves, not part of the definition.",
})}

// CurveEtaleCategoryDef — The category of the étale site over a base: the objects, with the embeddings of function fields as morphisms.
var CurveEtaleCategoryDef = curveEtaleCategoryDefThm{family.Define(registry.DefEntry{
	Name:  "CurveEtaleCategoryDef",
	Key:   "prop_336f9dd84b5b08e3",
	Const: "curve_etale_category",
	Type: "field_ops(A) → " +
		"A → " +
		"set(A) → " +
		"set(A) → " +
		"category_ops(prod(set(A), prod(set(A), set(A))), " +
		"    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))",
	Equations: []string{
		"∀F:field_ops(A). ∀t:A. ∀A₀ A₁:set(A). " +
			"    curve_etale_category(F, t, A₀, A₁) = " +
			"    category_from_hom( " +
			"        {U:prod(set(A), prod(set(A), set(A))) | etale_chart_pair(F, t, A₀, A₁, U)}, " +
			"        λV:prod(set(A), prod(set(A), set(A))). λU:prod(set(A), prod(set(A), set(A))). " +
			"            {σ:A → A | etale_chart_embedding(F, A₀, A₁, V, U, σ)}, " +
			"        λU:prod(set(A), prod(set(A), set(A))). " +
			"            normalize_on(etale_chart_field(F, U), F.zero, λx:A. x), " +
			"        λV:prod(set(A), prod(set(A), set(A))). " +
			"        λW:prod(set(A), prod(set(A), set(A))). " +
			"        λU:prod(set(A), prod(set(A), set(A))). " +
			"        λg:(A → A). " +
			"        λf:(A → A). " +
			"            f ∘ g)",
	},
	Deps: []registry.EntryLike{EtaleChartFieldDef, EtaleChartPairDef, EtaleChartEmbeddingDef},
	Reading: "A morphism is a triple of its source, its target and its map of " +
		"functions, which goes from the target's function field to the source's. The " +
		"composite of f from V to W with g from W to U has the map f ∘ g, which is " +
		"again zero off the function field of U. It is a category for every field and " +
		"every base; the base's triple is its terminal object when the base is biaffine.",
})}

// CurveEtaleCoverageDef — The covering families of an object: the finite families of morphisms into it that are jointly onto on closed points.
var CurveEtaleCoverageDef = curveEtaleCoverageDefThm{family.Define(registry.DefEntry{
	Name:  "CurveEtaleCoverageDef",
	Key:   "prop_46b11485142e95f3",
	Const: "curve_etale_coverage",
	Type: "field_ops(A) → " +
		"A → " +
		"set(A) → " +
		"set(A) → " +
		"prod(set(A), prod(set(A), set(A))) → " +
		"set(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)))",
	Equations: []string{
		"∀F:field_ops(A). ∀t:A. ∀A₀ A₁:set(A). ∀U:prod(set(A), prod(set(A), set(A))). " +
			"    curve_etale_coverage(F, t, A₀, A₁, U) = " +
			"    {S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | " +
			"        finite(S) ∧ " +
			"        (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"            f ∈ S ⇒ f ∈ curve_etale_category(F, t, A₀, A₁).morphisms ∧ f.target = U) ∧ " +
			"        (∀P:prod(set(A), set(A)). " +
			"            P ∈ etale_chart_points(F, U) ⇒ " +
			"            (∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"            ∃Q:prod(set(A), set(A)). " +
			"                f ∈ S ∧ Q ∈ etale_chart_points(F, f.source) ∧ etale_point_image(f, Q) = P))}",
	},
	Deps: []registry.EntryLike{EtaleChartPointsDef, EtalePointImageDef, CurveEtaleCategoryDef},
	Reading: "Every morphism of the site is étale, so a family is covering when every " +
		"closed point of the object is the image of a closed point of a member. The families are " +
		"finite: on a curve every covering family has a finite covering subfamily, so the sheaves " +
		"are the same, and finiteness is what the cohomology of the divisors reads. The empty " +
		"family covers exactly the objects with no closed point, of which a curve's site has none.",
})}

// EtalePlaceDef — A geometric point of the site over a base: a valuation ring of the ambient field that contains one of the base's chart rings.
var EtalePlaceDef = etalePlaceDefThm{family.Define(registry.DefEntry{
	Name:  "EtalePlaceDef",
	Key:   "prop_bab66f44da72f1c7",
	Const: "etale_place",
	Type:  "field_ops(A) → set(A) → set(A) → set(A) → bool",
	Equations: []string{
		"∀F:field_ops(A). ∀A₀ A₁ V:set(A). " +
			"    etale_place(F, A₀, A₁, V) ⇔ " +
			"    subring(field_ring(F), V) ∧ " +
			"    (∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V) ∧ " +
			"    (A₀ ⊆ V ∨ A₁ ⊆ V)",
	},
	Reading: "The whole field is a valuation ring and is the generic geometric point. " +
		"A smaller one that contains a chart ring is centred at a point of that chart; over " +
		"a curve with an algebraically closed field of constants and a separably closed F " +
		"these are the geometric points over the closed points. A valuation ring that " +
		"contains neither chart ring has no centre on the base and is not a point of the site.",
})}

// EtalePlaceLiftsDef — The lifts of a geometric point to an object: the embeddings of its function field in the ambient field, over the base, that carry one of its chart rings into the valuation ring.
var EtalePlaceLiftsDef = etalePlaceLiftsDefThm{family.Define(registry.DefEntry{
	Name:  "EtalePlaceLiftsDef",
	Key:   "prop_35d0c8ba099f28ea",
	Const: "etale_place_lifts",
	Type: "field_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"set(A) → " +
		"prod(set(A), prod(set(A), set(A))) → " +
		"set(A → A)",
	Equations: []string{
		"∀F:field_ops(A). ∀A₀ A₁ V:set(A). ∀U:prod(set(A), prod(set(A), set(A))). " +
			"    etale_place_lifts(F, A₀, A₁, V, U) = " +
			"    {ι:A → A | " +
			"        ι = normalize_on(etale_chart_field(F, U), F.zero, ι) ∧ " +
			"        ring_homomorphism(restrict_ring(field_ring(F), etale_chart_field(F, U)), " +
			"            field_ring(F), " +
			"            ι) ∧ " +
			"        (∀x:A. x ∈ A₀ ∪ A₁ ⇒ ι(x) = x) ∧ " +
			"        (image(ι, fst(U)) ⊆ V ∨ image(ι, fst(snd(U))) ⊆ V)}",
	},
	Deps: []registry.EntryLike{EtaleChartFieldDef},
	Reading: "A lift is a way of reading the functions of the object in the ambient field " +
		"so that the valuation ring has a centre on the object, on its first chart or its " +
		"second. A morphism f from W to U carries a lift ι of W to the lift ι ∘ f.map of U. For " +
		"the generic point, V the whole field, the lifts are all the embeddings over the base.",
})}
