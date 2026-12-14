package twist_quotient_bound

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_galois"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separating_parameter"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_point_count"
	"github.com/euc-ai/xugo/library/proofs/scheme/galois_good_fibres"
	"github.com/euc-ai/xugo/library/proofs/scheme/plane_model"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ExactGaloisClosure — a separating parameter, a finite Galois closure over its
// line and the exact constants of that closure: K, regular over the finite field
// k, has a separating parameter u (separating_parameter.SeparatingParameterExists);
// a finite Galois closure L of K over k(u) (separating_parameter.FiniteGaloisClosureExists);
// the exact constants of L, a finite field of q^r elements with r > 0, over which
// L is regular (function_field.ExactConstantFieldFinite); and the group of L over
// their line has a positive order, l(u) holding k(u)
// (field_automorphism.AutomorphismsOrderPositive).
var ExactGaloisClosure = exactGaloisClosureThm{family.Add(registry.ProofEntry{
	Name: "ExactGaloisClosure",
	Key:  "prop_856f6c12bb5abf2e",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "exact", Text: "λL:set(A). {x:A | x ∈ L ∧ algebraic_over(M, k, x)}"},
		},
		Binders: "∀M:field_on(A). ∀K k:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, K)",
			"finite(k)",
		},
		Conclusion: "∃u:A. ∃L:set(A). ∃r:num. " +
			"    u ∈ K ∧ " +
			"    ¬algebraic_over(M, k, u) ∧ " +
			"    finite_extension(M, field_adjoin(M, k, {u}), K) ∧ " +
			"    (∀x:A. x ∈ K ⇒ separable_over(M, field_adjoin(M, k, {u}), x)) ∧ " +
			"    subfield(M, L) ∧ " +
			"    K ⊆ L ∧ " +
			"    galois_over(M, field_adjoin(M, k, {u}), L) ∧ " +
			"    0 < r ∧ " +
			"    finite(«exact»(L)) ∧ " +
			"    regular_function_field(M, «exact»(L), L) ∧ " +
			"    card(«exact»(L)) = card(k) ^ r ∧ " +
			"    0 < card(field_automorphisms(M, field_adjoin(M, «exact»(L), {u}), L))",
	},
		func(a *Argument, M field.FieldFact[on.M], K, k *Expr[Set[A]], closed, regular, finiteK Fact) {
			fieldM := a.TermAs[FieldOps[A]]("M")
			regularity := function_field.RegularFunctionFieldDef.At(fieldM, k, K)
			base := a.Have(
				"k and K are subfields, k inside K",
				"subfield(M, k) ∧ subfield(M, K) ∧ k ⊆ K",
				By(regular, regularity))
			u, parameter := a.ObtainAs[A](
				"K has a separating parameter over k",
				"∃u:A. "+
					"    u ∈ K ∧ "+
					"    ¬algebraic_over(M, k, u) ∧ "+
					"    finite_extension(M, field_adjoin(M, k, {u}), K) ∧ "+
					"    (∀x:A. x ∈ K ⇒ separable_over(M, field_adjoin(M, k, {u}), x))",
				By(regular, regularity, separating_parameter.SeparatingParameterExists.Read(M).At(k, K)))
			L, closure := a.ObtainAs[Set[A]](
				"K has a finite Galois closure over k(u)",
				"∃L:set(A). subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, field_adjoin(M, k, {u}), L)",
				By(closed, base, parameter, separating_parameter.FiniteGaloisClosureExists.Read(M).At(k, K, u)))
			rational := a.TermAs[Set[A]]("field_adjoin(M, k, {u})")
			finiteOverRational := a.Have(
				"L is finite over k(u)",
				"finite_extension(M, field_adjoin(M, k, {u}), L)",
				By(closure, galois_correspondence.GaloisOverDef.At(fieldM, rational, L)))
			tower := a.Have(
				"k and u lie in L",
				"k ⊆ L ∧ u ∈ L",
				BySets(base, closure, parameter))
			exactFacts := a.Conjuncts(
				GroupPremises(
					base,
					closure,
					finiteK,
					tower,
					parameter,
					finiteOverRational,
					function_field.ExactConstantFieldFinite.Read(M).At(k, L, u)),
				"the exact constants are finite",
				"they are a subfield",
				"L is regular over them",
				"they have q^r points for some r > 0")
			finiteExact, subfieldExact, regularOverExact, sizedExact :=
				exactFacts[0], exactFacts[1], exactFacts[2], exactFacts[3]
			r, size := a.UnpackAs[Nat](sizedExact, "r")
			exact := a.TermAs[Set[A]]("«exact»(L)")
			between := a.Have(
				"the exact constants lie between k and L",
				"k ⊆ «exact»(L) ∧ «exact»(L) ⊆ L",
				BySets(M, base, tower, At(algebraic_element.MemberAlgebraic, fieldM, k)))
			line := a.Have(
				"l(u) is a subfield inside L, holding l and u",
				"subfield(M, field_adjoin(M, «exact»(L), {u})) ∧ "+
					"«exact»(L) ⊆ field_adjoin(M, «exact»(L), {u}) ∧ "+
					"u ∈ field_adjoin(M, «exact»(L), {u}) ∧ "+
					"field_adjoin(M, «exact»(L), {u}) ⊆ L",
				By(
					subfieldExact,
					closure,
					between,
					tower,
					algebraic_element.AdjoinElementBetween.Read(M).At(exact, L, u)))
			geometricLine := a.TermAs[Set[A]]("field_adjoin(M, «exact»(L), {u})")
			rationalInL := a.Have(
				"k(u) is a subfield inside L",
				"subfield(M, field_adjoin(M, k, {u})) ∧ field_adjoin(M, k, {u}) ⊆ L",
				By(base, closure, tower, algebraic_element.AdjoinElementBetween.Read(M).At(k, L, u)))
			rationalInLine := a.Have(
				"k(u) lies in l(u)",
				"field_adjoin(M, k, {u}) ⊆ field_adjoin(M, «exact»(L), {u})",
				By(
					base,
					line,
					between,
					set_order.SubsetTrans,
					algebraic_element.AdjoinElementBetween.Read(M).At(k, geometricLine, u)))
			positive := a.Have(
				"the group of L over l(u) has a positive order",
				"0 < card(field_automorphisms(M, field_adjoin(M, «exact»(L), {u}), L))",
				By(
					rationalInL,
					closure,
					finiteOverRational,
					rationalInLine,
					field_automorphism.AutomorphismsOrderPositive.Read(M).At(rational, geometricLine, L)))
			a.Take(u)
			a.Take(L)
			a.Take(r)
			a.Show(
				"these are the data stated",
				By(parameter, closure, size, finiteExact, regularOverExact, positive))
		}),
})}

// ExtendedConstantsData — what extending the constants to the field c of q^R
// elements does to the data of ExactGaloisClosure, for r dividing R. The exact
// constants of L lie in c (finite_field.FiniteSubfieldInConstants,
// finite_field.FiniteConstantsMono), so L·c is regular over c and Galois over c(u)
// with the group of L over l(u) (constant_composite.RegularConstantExtension,
// constant_galois.GeometricGaloisBaseChange), and K·c is regular, finite and
// separable over c(u). The subgroup of that group fixing K·l is carried by the
// isomorphism onto a subgroup H of the new group, and K·c is the fixed field of H.
var ExtendedConstantsData = extendedConstantsDataThm{family.Add(registry.ProofEntry{
	Name: "ExtendedConstantsData",
	Key:  "prop_526f66c0d3fd5156",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "exact", Text: "{x:A | x ∈ L ∧ algebraic_over(M, k, x)}"},
			{Name: "constants", Text: "finite_constants(field_ring(M), card(k), R)"},
			{Name: "tower", Text: "constant_composite(M, L, «constants»)"},
			{Name: "composite", Text: "constant_composite(M, K, «constants»)"},
			{Name: "line", Text: "field_adjoin(M, «constants», {u})"},
			{Name: "exactLine", Text: "field_adjoin(M, «exact», {u})"},
			{Name: "exactComposite", Text: "constant_composite(M, K, «exact»)"},
			{Name: "source", Text: "field_automorphisms(M, «exactLine», L)"},
			{Name: "target", Text: "field_automorphisms(M, «line», «tower»)"},
			{Name: "fixing", Text: "field_automorphisms(M, «exactComposite», L)"},
		},
		Binders: "∀M:field_on(A). ∀K k L:set(A). ∀u:A. ∀r R:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, K)",
			"finite(k)",
			"u ∈ K",
			"¬algebraic_over(M, k, u)",
			"finite_extension(M, field_adjoin(M, k, {u}), K)",
			"∀x:A. x ∈ K ⇒ separable_over(M, field_adjoin(M, k, {u}), x)",
			"subfield(M, L)",
			"K ⊆ L",
			"galois_over(M, field_adjoin(M, k, {u}), L)",
			"finite(«exact»)",
			"regular_function_field(M, «exact», L)",
			"card(«exact») = card(k) ^ r",
			"0 < R",
			"r ∣ R",
		},
		Conclusion: "subfield(M, «constants») ∧ " +
			"finite(«constants») ∧ " +
			"card(«constants») = card(k) ^ R ∧ " +
			"subfield(M, «composite») ∧ " +
			"regular_function_field(M, «constants», «composite») ∧ " +
			"regular_function_field(M, «constants», «tower») ∧ " +
			"u ∈ «composite» ∧ " +
			"u ∈ «tower» ∧ " +
			"¬algebraic_over(M, «constants», u) ∧ " +
			"galois_over(M, «line», «tower») ∧ " +
			"finite_extension(M, «line», «composite») ∧ " +
			"(∀x:A. x ∈ «composite» ⇒ separable_over(M, «line», x)) ∧ " +
			"card(«target») = card(«source») ∧ " +
			"(∃H:set(permutation(A)). " +
			"    subgroup(galois_group(M, «line», «tower»), H) ∧ «composite» = fixed_field(«tower», H))",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, L *Expr[Set[A]],
			u *Expr[A],
			r, R *Expr[Nat],
			closed, regular, finiteK Fact,
			uInK, transcendental, finiteOverRational, separable Fact,
			inField, KInL, galois Fact,
			finiteExact, regularL, exactSize Fact,
			positiveR, divides Fact,
		) {
			fieldM := a.TermAs[FieldOps[A]]("M")
			ring := a.TermAs[module_record.RingOps[A]]("field_ring(M)")
			exact := a.TermAs[Set[A]]("«exact»")
			constants := a.TermAs[Set[A]]("«constants»")
			line := a.TermAs[Set[A]]("«line»")
			tower := a.TermAs[Set[A]]("«tower»")
			order := a.TermAs[Nat]("card(k)")
			compositeData := constant_galois.ConstantCompositeData.Read(M).At(K, k, R)
			data := a.Have(
				"the constants of degree R are a finite subfield above k, and K·c is a subfield holding K and c",
				"subfield(M, k) ∧ "+
					"subfield(M, K) ∧ "+
					"k ⊆ K ∧ "+
					"subfield(M, «constants») ∧ "+
					"k ⊆ «constants» ∧ "+
					"finite(«constants») ∧ "+
					"finite_extension(M, k, «constants») ∧ "+
					"subfield(M, «composite») ∧ "+
					"K ⊆ «composite» ∧ "+
					"«constants» ⊆ «composite»",
				By(closed, regular, finiteK, positiveR, compositeData))
			size := a.Have(
				"c has q^R points",
				"card(«constants») = card(k) ^ R",
				By(
					closed,
					data,
					finiteK,
					positiveR,
					finite_field.FiniteConstantsSubfield.Read(M).At(k, R),
					cardinality.HasSizeDef))
			geometric := a.Conjuncts(
				a.Have(
					"the Galois data of L pass to L·c over c(u)",
					"galois_over(M, «line», «tower») ∧ "+
						"extension_degree(M, «line», «tower») = card(«source») ∧ "+
						"(∃rho:(permutation(A) → permutation(A)). "+
						"    group_isomorphism(galois_group(M, «exactLine», L), galois_group(M, «line», «tower»), rho) ∧ "+
						"    fixed_field(«tower», image(rho, «fixing»)) = «composite»)",
					By(
						closed,
						data,
						finiteK,
						inField,
						KInL,
						uInK,
						transcendental,
						galois,
						exactSize,
						positiveR,
						divides,
						constant_galois.GeometricGaloisBaseChange.Read(M).At(k, exact, K, L, u, r, R))),
				"L·c is Galois over c(u)",
				"its degree there is the order of the group of L over l(u)",
				"an isomorphism of the groups has the fixed field K·c")
			galoisTower, degree, isomorphic := geometric[0], geometric[1], geometric[2]
			rho, isomorphism := a.UnpackAs[Fun[Permutation[A], Permutation[A]]](isomorphic, "rho")
			exactSubfield := a.Have(
				"the exact constants are a subfield",
				"subfield(M, «exact»)",
				By(regularL, function_field.RegularFunctionFieldDef.At(fieldM, exact, L)))
			inFrobenius := a.Have(
				"the exact constants are fixed by the q^r-th power",
				"«exact» ⊆ finite_constants(field_ring(M), card(k), r)",
				By(
					exactSubfield,
					finiteExact,
					exactSize,
					finite_field.FiniteSubfieldInConstants.Read(M).At(exact, order, r)))
			exactInConstants := a.Have(
				"so they lie in c, r dividing R",
				"«exact» ⊆ «constants»",
				By(
					divides,
					inFrobenius,
					field.RingOn.Read(M),
					finite_field.FiniteConstantsMono.At(ring, order, r, R),
					set_order.SubsetTrans))
			finiteOverExact := a.Have(
				"c is finite over the exact constants",
				"finite_extension(M, «exact», «constants»)",
				By(
					exactSubfield,
					data,
					exactInConstants,
					finite_field.FiniteSubfieldSize.Read(M).At(exact, constants)))
			regularTower := a.Have(
				"L·c is regular over c",
				"regular_function_field(M, «constants», «tower»)",
				By(
					regularL,
					data,
					exactInConstants,
					finiteOverExact,
					constant_composite.RegularConstantExtension.Read(M).At(exact, L, constants)))
			regularComposite := a.Have(
				"K·c is regular over c, and finite and separable over c(u)",
				"regular_function_field(M, «constants», «composite») ∧ "+
					"finite_extension(M, «line», «composite») ∧ "+
					"(∀x:A. x ∈ «composite» ⇒ separable_over(M, «line», x))",
				By(
					regular,
					data,
					uInK,
					transcendental,
					finiteOverRational,
					separable,
					constant_composite.RegularConstantExtension.Read(M).At(k, K, constants)))
			towerData := a.Have(
				"L·c is a subfield holding L and c",
				"subfield(M, «tower») ∧ L ⊆ «tower» ∧ «constants» ⊆ «tower»",
				By(inField, data, constant_composite.ConstantCompositeSubfield.Read(M).At(L, constants)))
			uInFields := a.Have(
				"u lies in K·c and in L·c",
				"u ∈ «composite» ∧ u ∈ «tower»",
				BySets(uInK, data, KInL, towerData))
			uInM := a.MemberOf[on.M](u, a.Have(
				"u lies in M",
				"u ∈ M.carrier",
				BySets(uInFields, towerData, field.SubfieldSubset.At(fieldM, tower))))
			transcendentalOverConstants := a.Have(
				"u stays transcendental over c",
				"¬algebraic_over(M, «constants», u)",
				By(data, transcendental, algebraic_element.ConstantTranscendental.Read(M).At(k, constants, uInM)))
			lineInTower := a.Have(
				"c(u) is a subfield inside L·c",
				"subfield(M, «line») ∧ «line» ⊆ «tower»",
				By(
					data,
					towerData,
					uInFields,
					algebraic_element.AdjoinElementBetween.Read(M).At(constants, tower, u)))
			finiteOverLine := a.Have(
				"L·c is finite over c(u)",
				"finite_extension(M, «line», «tower»)",
				By(galoisTower, galois_correspondence.GaloisOverDef.At(fieldM, line, tower)))
			sameOrder := a.Have(
				"the group of L·c over c(u) has its degree for order, the order of the group of L over l(u)",
				"card(«target») = card(«source»)",
				By(
					towerData,
					lineInTower,
					finiteOverLine,
					galoisTower,
					degree,
					galois_correspondence.GaloisIffCard.Read(M).At(line, tower)))
			exactCompositeField := a.TermAs[Set[A]]("«exactComposite»")
			exactComposite := a.Have(
				"K·l is a subfield holding K and l",
				"subfield(M, «exactComposite») ∧ K ⊆ «exactComposite» ∧ «exact» ⊆ «exactComposite»",
				By(data, exactSubfield, constant_composite.ConstantCompositeSubfield.Read(M).At(K, exact)))
			uInExactComposite := a.Have(
				"u lies in K·l",
				"u ∈ «exactComposite»",
				BySets(uInK, exactComposite))
			geometricLine := a.TermAs[Set[A]]("«exactLine»")
			lineInComposite := a.Have(
				"l(u) lies in K·l",
				"«exactLine» ⊆ «exactComposite»",
				By(
					exactSubfield,
					exactComposite,
					uInExactComposite,
					algebraic_element.AdjoinElementBetween.Read(M).At(exact, exactCompositeField, u)))
			sourceGroup := a.TermAs[group.GroupOps[Permutation[A]]]("galois_group(M, «exactLine», L)")
			targetGroup := a.TermAs[group.GroupOps[Permutation[A]]]("galois_group(M, «line», «tower»)")
			imageSubgroup := a.Have(
				"rho carries the subgroup fixing K·l of the group of L "+
					"over l(u) to a subgroup of the group of L·c over c(u)",
				"subgroup(galois_group(M, «line», «tower»), image(rho, «fixing»))",
				By(
					isomorphism,
					lineInComposite,
					group_homomorphism.IsomorphismHomomorphism.At(sourceGroup, targetGroup, rho),
					field_automorphism.AutomorphismsTowerSubgroup.Read(M).At(geometricLine, exactCompositeField, L),
					group_homomorphism.SubgroupImage))
			subgroupWithFixedField := a.Have(
				"K·c is the fixed field of that subgroup",
				"∃H:set(permutation(A)). "+
					"    subgroup(galois_group(M, «line», «tower»), H) ∧ «composite» = fixed_field(«tower», H)",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Set[Permutation[A]]]("image(rho, «fixing»)"))
					b.Show(
						"the isomorphism states its fixed field",
						By(imageSubgroup, isomorphism))
				}))
			a.Show(
				"these are the data stated",
				By(
					data,
					size,
					regularComposite,
					regularTower,
					uInFields,
					transcendentalOverConstants,
					galoisTower,
					sameOrder,
					subgroupWithFixedField))
		}),
})}

// SeparatingModelCoarseBound — a function field K, fixed by a subgroup H of the
// group of a Galois extension L of k(u), has a plane model over the line of its
// separating parameter u, and over a field of r² elements its count lies within
// B·r^m of card(k)^m + 1: L has a good open
// (galois_good_fibres.GaloisGoodFibresAreTorsors), K an integral plane model
// (plane_model.IntegralPlaneModelExists), which is a curve over the line
// (plane_model.PlaneEquationBiaffineCurve), and QuotientTwoSidedCoarseBound applies.
var SeparatingModelCoarseBound = separatingModelCoarseBoundThm{family.Add(registry.ProofEntry{
	Name: "SeparatingModelCoarseBound",
	Key:  "prop_f10dc7d63c1e460",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "base", Text: "field_adjoin(M, k, {u})"},
			{Name: "chart", Text: "λz:A. plane_chart_zero(restrict_ring(field_ring(M), K), k, u, z)"},
		},
		Binders: "∀M:field_on(A). ∀K k L:set(A). ∀u:A. ∀H:set(permutation(A)). ∀r:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, K)",
			"finite(k)",
			"u ∈ K",
			"¬algebraic_over(M, k, u)",
			"finite_extension(M, «base», K)",
			"∀x:A. x ∈ K ⇒ separable_over(M, «base», x)",
			"regular_function_field(M, k, L)",
			"u ∈ L",
			"galois_over(M, «base», L)",
			"subgroup(galois_group(M, «base», L), H)",
			"K = fixed_field(L, H)",
			"card(k) = r * r",
		},
		Conclusion: "∃P₀ P₁ P₀₁:set(A). " +
			"    curve_over_line(restrict_field(M, K), k, u, P₀, P₁, P₀₁) ∧ " +
			"    (∃B m₀:num. ∀m:num. " +
			"        0 < m ∧ m₀ ≤ m ∧ card(field_automorphisms(M, «base», L)) ∣ m - 1 ⇒ " +
			"        dist((curve_extension_count(field_ring(M), k, P₀, P₁, P₀₁, m), card(k) ^ m + 1)) ≤ " +
			"        B * r ^ m)",
	},
		func(
			arg *Argument,
			M field.FieldFact[on.M],
			K, k, L *Expr[Set[A]],
			u *Expr[A],
			H *Expr[Set[Permutation[A]]],
			r *Expr[Nat],
			closed, regularK, finiteK Fact,
			uInK, transcendental, finiteOverLine, separable Fact,
			regularL, uInL, galois Fact,
			isSubgroup, fixed, square Fact,
		) {
			_, _, goodOpen := arg.Obtain2As[Set[A], Fun[Nat, A]](
				"L has a good open over the line of u",
				"∃C:set(A). ∃a:(num → A). galois_good_open(mk_good_chart(M, k, L, u, C, a))",
				By(
					closed,
					regularL,
					finiteK,
					uInL,
					transcendental,
					galois,
					galois_good_fibres.GaloisGoodFibresAreTorsors.Read(M).At(k, L, u)))
			_, _, _, planeModel := arg.Obtain3As[A, Fun[Nat, A], Nat](
				"K has an integral plane model over the line of u",
				"∃z:A. ∃F:(num → A). ∃b:num. integral_plane_model(mk_plane(M, K, k, u, z, F, b))",
				By(
					regularK,
					uInK,
					transcendental,
					finiteOverLine,
					separable,
					plane_model.IntegralPlaneModelExists.Read(M).At(K, k, u)))
			chartZero := arg.TermAs[Set[A]]("«chart»(z)")
			chartOne := arg.TermAs[Set[A]]("plane_chart_one(restrict_field(M, K), k, u, z, b)")
			overlap := arg.TermAs[Set[A]]("ring_away(restrict_ring(field_ring(M), K), «chart»(z), u)")
			curve := arg.Have(
				"the plane model is a curve over the line of u",
				"curve_over_line(restrict_field(M, K), "+
					"    k, "+
					"    u, "+
					"    «chart»(z), "+
					"    plane_chart_one(restrict_field(M, K), k, u, z, b), "+
					"    ring_away(restrict_ring(field_ring(M), K), «chart»(z), u))",
				By(Read(plane_model.PlaneEquationBiaffineCurve, planeModel)))
			arg.Take(chartZero)
			arg.Take(chartOne)
			arg.Take(overlap)
			arg.Show(
				"the quotient bound holds for it",
				By(
					closed,
					curve,
					regularK,
					isSubgroup,
					fixed,
					square,
					At(Read(QuotientTwoSidedCoarseBound, goodOpen), K, chartZero, chartOne, overlap, H, r)))
		}),
})}

// CoarseBoundAtExtendedConstants — the coarse bound at 2R·m for a fixed R with r
// dividing 2R: over the field c of q^(2R) elements, which holds the exact constants,
// the curve K·c has (q^R)² constants and a plane model bounded by
// SeparatingModelCoarseBound with the data of ExtendedConstantsData. The extended
// charts of the given curve count, at m, what the curve counts at 2R·m
// (curve_point_count.ExtensionCountBaseChange), and stay within a fixed C of the plane
// model (curve_point_count.ExtensionCountComparison), which the triangle inequality
// adds to the bound. The exponents are read in q by (q^(2R))^m = q^(2R·m) and
// (q^R)^m = q^(R·m).
var CoarseBoundAtExtendedConstants = coarseBoundAtExtendedConstantsThm{family.Add(registry.ProofEntry{
	Name: "CoarseBoundAtExtendedConstants",
	Key:  "prop_eba4f6cd1a1ffe2a",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "exact", Text: "{x:A | x ∈ L ∧ algebraic_over(X.ambient, X.constants, x)}"},
			{Name: "squareConstants", Text: "finite_constants(field_ring(X.ambient), " +
				"    card(X.constants), " +
				"    2 * R)"},
			{Name: "tower", Text: "constant_composite(X.ambient, L, «squareConstants»)"},
			{Name: "composite", Text: "constant_composite(X.ambient, X.functions, «squareConstants»)"},
			{Name: "line", Text: "field_adjoin(X.ambient, «squareConstants», {u})"},
			{Name: "chart", Text: "λP:set(A). constant_chart(field_ring(X.ambient), «squareConstants», P)"},
			{Name: "source", Text: "field_automorphisms(X.ambient, field_adjoin(X.ambient, «exact», {u}), L)"},
			{Name: "target", Text: "field_automorphisms(X.ambient, «line», «tower»)"},
		},
		Binders: "∀X:geometric_curve_on(A). ∀L:set(A). ∀u:A. ∀r R:num.",
		Hypotheses: []string{
			"u ∈ X.functions",
			"¬algebraic_over(X.ambient, X.constants, u)",
			"finite_extension(X.ambient, field_adjoin(X.ambient, X.constants, {u}), X.functions)",
			"∀x:A. x ∈ X.functions ⇒ separable_over(X.ambient, field_adjoin(X.ambient, X.constants, {u}), x)",
			"subfield(X.ambient, L)",
			"X.functions ⊆ L",
			"galois_over(X.ambient, field_adjoin(X.ambient, X.constants, {u}), L)",
			"finite(«exact»)",
			"regular_function_field(X.ambient, «exact», L)",
			"card(«exact») = card(X.constants) ^ r",
			"0 < R",
			"r ∣ 2 * R",
		},
		Conclusion: "∃B m₀:num. ∀m:num. " +
			"    0 < m ∧ m₀ ≤ m ∧ card(«source») ∣ m - 1 ⇒ " +
			"    dist((curve_extension_count(field_ring(X.ambient), " +
			"                X.constants, " +
			"                X.chart0, " +
			"                X.chart1, " +
			"                X.overlap, " +
			"                2 * R * m), " +
			"            card(X.constants) ^ (2 * R * m) + 1)) ≤ " +
			"    B * card(X.constants) ^ (R * m)",
	},
		func(
			a *Argument,
			x Fact,
			L *Expr[Set[A]],
			u *Expr[A],
			r, R *Expr[Nat],
			uInK, transcendental, finiteOverRational, separable Fact,
			subfieldL, KInL, galois Fact,
			finiteExact, regularL, exactSize Fact,
			positiveR, rDividesTwiceR Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, K, k, A0, A1, A01, t :=
				curveX.Ambient,
				curveX.Functions,
				curveX.Constants,
				curveX.Chart0,
				curveX.Chart1,
				curveX.Overlap,
				curveX.Coordinate
			closed, subfieldK := curveX.Closed, curveX.Subfield
			curve := curveX.Smooth
			smooth := a.Unfolded(curve, smooth_curve.SmoothFiniteFieldCurveDef)
			fieldM := a.TermAs[FieldOps[A]]("X.ambient")
			order := a.TermAs[Nat]("card(X.constants)")
			twiceR := a.TermAs[Nat]("2 * R")
			squareConstants := a.TermAs[Set[A]]("«squareConstants»")
			tower := a.TermAs[Set[A]]("«tower»")
			composite := a.TermAs[Set[A]]("«composite»")
			regular := a.Have(
				"K is regular over k in M",
				"regular_function_field(X.ambient, X.constants, X.functions)",
				By(subfieldK, curve, curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t)))
			finiteConstants := a.Have(
				"the constants of a smooth curve are finite",
				"finite(X.constants)",
				By(smooth))
			positiveTwiceR := a.Have(
				"2R is positive",
				"0 < 2 * R",
				ByArith(positiveR))
			data := GroupPremises(
				closed,
				regular,
				finiteConstants,
				uInK,
				transcendental,
				finiteOverRational,
				separable,
				subfieldL,
				KInL,
				galois,
				finiteExact,
				regularL,
				exactSize,
				positiveTwiceR,
				rDividesTwiceR,
				ExtendedConstantsData.Read(M).At(K, k, L, u, r, twiceR))
			H, subgroupH := a.ObtainAs[Set[Permutation[A]]](
				"K·c is the fixed field of a subgroup H of the group of L·c over c(u)",
				"∃H:set(permutation(A)). "+
					"    subgroup(galois_group(X.ambient, «line», «tower»), H) ∧ «composite» = fixed_field(«tower», H)",
				By(data))
			root := a.TermAs[Nat]("card(X.constants) ^ R")
			square := a.Have(
				"so c has (q^R)² points, q^(2R) being (q²)^R",
				"card(«squareConstants») = card(X.constants) ^ R * card(X.constants) ^ R",
				By(
					data,
					nat_arith.PowPow.At(order, a.TermAs[Nat]("2"), R),
					nat_arith.PowTwo.At(order),
					nat_arith.MulPowDistrib.At(order, order, R)))
			chart0, chart1, chart01 :=
				a.TermAs[Set[A]]("«chart»(X.chart0)"),
				a.TermAs[Set[A]]("«chart»(X.chart1)"),
				a.TermAs[Set[A]]("«chart»(X.overlap)")
			P0, P1, P01, model := a.Obtain3As[Set[A], Set[A], Set[A]](
				"K·c has a plane model over the line of u, its count at m within "+
					"B·(q^R)^m of card(c)^m + 1 when m - 1 is a multiple of |G|",
				"∃P₀ P₁ P₀₁:set(A). "+
					"    curve_over_line(restrict_field(X.ambient, «composite»), "+
					"        «squareConstants», "+
					"        u, "+
					"        P₀, "+
					"        P₁, "+
					"        P₀₁) ∧ "+
					"    (∃B m₁:num. ∀m:num. "+
					"        0 < m ∧ m₁ ≤ m ∧ card(«target») ∣ m - 1 ⇒ "+
					"        dist((curve_extension_count(field_ring(X.ambient), «squareConstants», P₀, P₁, P₀₁, m), "+
					"                card(«squareConstants») ^ m + 1)) ≤ "+
					"        B * (card(X.constants) ^ R) ^ m)",
				By(
					closed,
					data,
					subgroupH,
					square,
					SeparatingModelCoarseBound.Read(M).At(composite, squareConstants, tower, u, H, root)))
			modelParts := a.Conjuncts(
				model,
				"the plane model is a curve over the line of u",
				"it has a bound B past a threshold")
			curveP, boundedModel := modelParts[0], modelParts[1]
			_, threshold, boundAt := a.Unpack2As[Nat, Nat](boundedModel, "B", "m₁")
			extended := a.Have(
				"the charts extended to c are a smooth curve with function field K·c",
				"smooth_finite_curve(restrict_field(X.ambient, «composite»), "+
					"    «squareConstants», "+
					"    X.coordinate, "+
					"    «chart»(X.chart0), "+
					"    «chart»(X.chart1), "+
					"    «chart»(X.overlap))",
				By(
					closed,
					subfieldK,
					curve,
					positiveTwiceR,
					curve_constant_extension.SmoothCurveConstantExtension.Read(x).At(twiceR)))
			overLine := a.Have(
				"so they are a curve over the line of t",
				"curve_over_line(restrict_field(X.ambient, «composite»), "+
					"    «squareConstants», "+
					"    X.coordinate, "+
					"    «chart»(X.chart0), "+
					"    «chart»(X.chart1), "+
					"    «chart»(X.overlap))",
				By(a.Unfolded(extended, smooth_curve.SmoothFiniteFieldCurveDef)))
			_, compared := a.ObtainAs[Nat](
				"the extended curve and the plane model count alike up to a fixed C",
				"∃C:num. ∀m:num. "+
					"    0 < m ⇒ "+
					"    dist((curve_extension_count(field_ring(X.ambient), "+
					"                «squareConstants», "+
					"                «chart»(X.chart0), "+
					"                «chart»(X.chart1), "+
					"                «chart»(X.overlap), "+
					"                m), "+
					"            curve_extension_count(field_ring(X.ambient), «squareConstants», P₀, P₁, P₀₁, m))) ≤ "+
					"    C",
				By(
					closed,
					data,
					overLine,
					curveP,
					curve_point_count.ExtensionCountComparison.Read(M).At(
						composite, squareConstants, chart0, chart1, chart01, t, P0, P1, P01, u)))
			kSubfield := a.Have(
				"k is a subfield",
				"subfield(X.ambient, X.constants)",
				By(regular, function_field.RegularFunctionFieldDef.At(fieldM, k, K)))
			atLeastTwo := a.Have(
				"k is a finite subfield, so it has at least two elements",
				"2 ≤ card(X.constants)",
				By(kSubfield, finiteConstants, finite_field.FiniteSubfieldPrimePower.Read(M).At(k)))
			a.Take(a.TermAs[Nat]("B + C"))
			a.Take(threshold)
			m := a.FixAs[Nat]("m")
			assumed := a.Conjuncts(
				a.Assume(),
				"m is positive",
				"m passes the threshold",
				"|G| divides m - 1")
			positive, past, divides := assumed[0], assumed[1], assumed[2]
			admissible := a.Have(
				"the groups have one order, so |G| divides m - 1 for the new group too",
				"card(«target») ∣ m - 1",
				By(divides, data))
			sameCount := a.Have(
				"the extended curve counts at m what the curve counts at 2R·m",
				"curve_extension_count(field_ring(X.ambient), "+
					"    «squareConstants», "+
					"    «chart»(X.chart0), "+
					"    «chart»(X.chart1), "+
					"    «chart»(X.overlap), "+
					"    m) = "+
					"curve_extension_count(field_ring(X.ambient), "+
					"    X.constants, "+
					"    X.chart0, "+
					"    X.chart1, "+
					"    X.overlap, "+
					"    2 * R * m)",
				By(
					closed,
					subfieldK,
					curve,
					positiveTwiceR,
					positive,
					curve_point_count.ExtensionCountBaseChange.Read(x).At(twiceR, m)))
			samePowers := a.Have(
				"(q^(2R))^m is q^(2R·m), and (q^R)^m is q^(R·m)",
				"card(«squareConstants») ^ m = card(X.constants) ^ (2 * R * m) ∧ "+
					"(card(X.constants) ^ R) ^ m = card(X.constants) ^ (R * m)",
				By(data, nat_arith.PowPow.At(order, twiceR, m), nat_arith.PowPow.At(order, R, m)))
			modelAtM := a.Have(
				"the plane model's bound at m, in powers of q",
				"dist((curve_extension_count(field_ring(X.ambient), «squareConstants», P₀, P₁, P₀₁, m), "+
					"        card(X.constants) ^ (2 * R * m) + 1)) ≤ "+
					"B * card(X.constants) ^ (R * m)",
				By(boundAt.At(m), positive, past, admissible, samePowers))
			powerPositive := a.Have(
				"q^(R·m) is positive",
				"0 < card(X.constants) ^ (R * m)",
				ByArith(atLeastTwo, nat_order.PowPositive.At(order, a.TermAs[Nat]("R * m"))))
			a.Show(
				"the triangle through the plane model's count adds C to the bound, q^(R·m) ≥ 1 absorbing it",
				ByArith(
					compared.At(m),
					positive,
					sameCount,
					modelAtM,
					powerPositive,
					nat_monus.DistTriangle.At(
						a.TermAs[Nat](
							"curve_extension_count(field_ring(X.ambient), "+
								"    X.constants, "+
								"    X.chart0, "+
								"    X.chart1, "+
								"    X.overlap, "+
								"    2 * R * m)"),
						a.TermAs[Nat]("curve_extension_count(field_ring(X.ambient), «squareConstants», P₀, P₁, P₀₁, m)"),
						a.TermAs[Nat]("card(X.constants) ^ (2 * R * m) + 1"))))
		}),
})}

// AdmissibleExponent — m = 1 + h·n, for h > 0, is positive, at least n, and m - 1
// is a multiple of h.
var AdmissibleExponent = admissibleExponentThm{family.Add(registry.ProofEntry{
	Name: "AdmissibleExponent",
	Key:  "prop_8e7e754396d4870d",
	Build: family.Theorem(Statement{
		Binders:    "∀h n:num.",
		Hypotheses: []string{"0 < h"},
		Conclusion: "0 < 1 + h * n ∧ n ≤ 1 + h * n ∧ h ∣ (1 + h * n) - 1",
	},
		func(a *Argument, h, n *Expr[Nat], positive Fact) {
			shift := a.Have(
				"m - 1 is h·n",
				"(1 + h * n) - 1 = h * n",
				ByArith())
			atLeast := a.Have(
				"n is at most n·h",
				"n ≤ n * h",
				ByArith(positive, nat_order.LessEqSelfMul.At(n, h)))
			divides := a.Have(
				"so h divides m - 1",
				"h ∣ (1 + h * n) - 1",
				By(shift, nat_divides.DividesOwnMultiple.At(h, n)))
			a.Show(
				"m is positive and at least n",
				ByArith(atLeast, divides))
		}),
})}

// CoarseBoundAfterAdmissibleBaseChange — a Galois closure with its exact
// constants (ExactGaloisClosure) fixes r, their degree, and h₀ = |G₀|, G₀ its
// group over the exact constants' line. For R with r dividing 2R the count at 2R·m
// lies within B·q^(R·m) of q^(2R·m) + 1 for m past a threshold with |G₀| dividing
// m - 1 (CoarseBoundAtExtendedConstants), and m = 1 + h₀·n is such an m once n
// passes the threshold (AdmissibleExponent).
var CoarseBoundAfterAdmissibleBaseChange = coarseBoundAfterAdmissibleBaseChangeThm{family.Add(registry.ProofEntry{
	Name: "CoarseBoundAfterAdmissibleBaseChange",
	Key:  "prop_3c049f5959ff5e27",
	Reading: "r and h₀ come before R, the bound B and the threshold n₀ after it: each " +
		"positive R with r dividing 2R has a bound of its own on the count at 2R(1 + h₀n), " +
		"and nothing is uniform in R. So R may be chosen once the reciprocal roots of the " +
		"curve are known: weil_curve.CurveReciprocalRootsUpperModulus takes R a multiple " +
		"of r past every collision of the roots' powers, and reads this theorem at that R.",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "exact", Text: "λL:set(A). {x:A | x ∈ L ∧ algebraic_over(X.ambient, X.constants, x)}"},
		},
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "∃r h₀:num. " +
			"    0 < r ∧ " +
			"    0 < h₀ ∧ " +
			"    (∀R:num. " +
			"        0 < R ∧ r ∣ 2 * R ⇒ " +
			"        ∃B n₀:num. ∀n:num. " +
			"            n₀ ≤ n ⇒ " +
			"            dist((curve_extension_count(field_ring(X.ambient), " +
			"                        X.constants, " +
			"                        X.chart0, " +
			"                        X.chart1, " +
			"                        X.overlap, " +
			"                        2 * R * (1 + h₀ * n)), " +
			"                    card(X.constants) ^ (2 * R * (1 + h₀ * n)) + 1)) ≤ " +
			"            B * card(X.constants) ^ (R * (1 + h₀ * n)))",
	},
		func(
			a *Argument,
			x Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, K, k, A0, A1, A01, t :=
				curveX.Ambient,
				curveX.Functions,
				curveX.Constants,
				curveX.Chart0,
				curveX.Chart1,
				curveX.Overlap,
				curveX.Coordinate
			closed, inField := curveX.Closed, curveX.Subfield
			curve := curveX.Smooth
			smooth := a.Unfolded(curve, smooth_curve.SmoothFiniteFieldCurveDef)
			regularOverK := a.Have(
				"K is regular over k in M",
				"regular_function_field(X.ambient, X.constants, X.functions)",
				By(inField, curve, curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t)))
			finiteConstants := a.Have(
				"the constants of a smooth curve are finite",
				"finite(X.constants)",
				By(smooth))
			u, L, r, data := a.Unpack3As[A, Set[A], Nat](
				GroupPremises(closed, regularOverK, finiteConstants, ExactGaloisClosure.Read(M).At(K, k)),
				"u",
				"L",
				"r")
			h, hDef := a.LetAs[Nat](
				"h₀",
				"card(field_automorphisms(X.ambient, field_adjoin(X.ambient, «exact»(L), {u}), L))")
			positiveOrder := a.Have(
				"the geometric group has a positive order",
				"0 < h₀",
				By(data, hDef))
			a.Take(r)
			a.Take(h)
			a.Show(
				"r and the order of the geometric group serve",
				SplitConjAll(
					Case(
						"r is positive",
						By(data)),
					Case(
						"the order is positive",
						By(positiveOrder)),
					Case(
						"each admissible R has its bound and threshold",
						Derive(func(b *Argument) {
							R := b.FixAs[Nat]("R")
							given := b.Conjuncts(
								b.Assume(),
								"R is positive",
								"r divides 2R")
							positiveR, rDividesTwiceR := given[0], given[1]
							bound, threshold, boundAt := b.Unpack2As[Nat, Nat](
								GroupPremises(
									data,
									positiveR,
									rDividesTwiceR,
									CoarseBoundAtExtendedConstants.Read(x).AsFact().At(L, u, r, R)),
								"B",
								"m₀")
							b.Take(bound)
							b.Take(threshold)
							n := b.FixAs[Nat]("n")
							past := b.Assume()
							m := b.TermAs[Nat]("1 + h₀ * n")
							exponent := AdmissibleExponent.At(h, n)
							pastThreshold := b.Have(
								"m = 1 + h₀ n passes the threshold with n",
								"m₀ ≤ 1 + h₀ * n",
								ByArith(past, positiveOrder, exponent))
							b.Show(
								"m is admissible, and the bound at m is the claim",
								By(boundAt.At(m), positiveOrder, exponent, pastThreshold, hDef))
						}))))
		}),
})}
