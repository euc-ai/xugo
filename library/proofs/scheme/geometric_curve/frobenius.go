package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/constant_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricFrobenius — the Frobenius of the geometric function field is the
// one automorphism over K raising every closed constant to the power card(k);
// it maps each of the three geometric charts onto itself, and the field its
// r-th power fixes is the function field of the level r. The function field
// of a smooth curve over a finite field is regular over it, so the composite
// with the closed constants has exactly one such automorphism
// (constant_twist.ClosedConstantFrobeniusExists and
// constant_twist.ClosedConstantFrobeniusUnique), the one the definition
// chooses, and its fixed fields are the levels
// (constant_twist.ClosedConstantFrobeniusFixedField). A geometric chart is the
// span over the closed constants of a chart of K; the Frobenius fixes the
// chart of K and permutes the closed constants
// (constant_twist.ClosedConstantFrobeniusRestricts), so it maps the span onto
// itself.
var GeometricFrobenius = geometricFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "GeometricFrobenius",
	Key:  "prop_65799f9565de47a2",
	Reading: "The first three conjuncts say the choice in geometric_frobenius is of the one " +
		"automorphism with its two properties. At r = 1 the level's constants are k and its field is K: " +
		"the fixed field of the Frobenius is the function field of the curve. The Frobenius is " +
		"semilinear over the closed constants, not linear. The last conjunct asks r positive: the level " +
		"0 has every member of M as a constant, and its field is not the fixed field of the identity.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "geometric_frobenius(X.ambient, X.functions, X.constants) ∈ " +
			"field_automorphisms(X.ambient, X.functions, «geometricField») ∧ " +
			"(∀c:A. " +
			"    c ∈ algebraic_elements(X.ambient, X.constants) ⇒ " +
			"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), c) = " +
			"    monoid_pow(X.ambient.mul, X.ambient.one, c, card(X.constants))) ∧ " +
			"(∀p:permutation(A). " +
			"    p ∈ field_automorphisms(X.ambient, X.functions, «geometricField») ∧ " +
			"    (∀c:A. " +
			"        c ∈ algebraic_elements(X.ambient, X.constants) ⇒ " +
			"        permutation_map(p, c) = " +
			"        monoid_pow(X.ambient.mul, X.ambient.one, c, card(X.constants))) ⇒ " +
			"    p = geometric_frobenius(X.ambient, X.functions, X.constants)) ∧ " +
			"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), " +
			"    «geometricChart0») = " +
			"«geometricChart0» ∧ " +
			"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), " +
			"    «geometricChart1») = " +
			"«geometricChart1» ∧ " +
			"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), " +
			"    «geometricOverlap») = " +
			"«geometricOverlap» ∧ " +
			"(∀r:num. 0 < r ⇒ fixed_field(«geometricField», {«frobeniusPower»(r)}) = «levelField»(r))",
	}, func(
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
		closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		ops := a.TermAs[FieldOps[A]]("X.ambient")
		baseField := a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)")
		closure := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		geometric := a.TermAs[Set[A]]("«geometricField»")
		frobenius := a.TermAs[symmetric_group.Permutation[A]](
			"geometric_frobenius(X.ambient, X.functions, X.constants)")
		regular := a.Have(
			"the function field is regular over its finite constant field",
			"regular_function_field(X.ambient, X.constants, X.functions) ∧ "+
				"subfield(X.ambient, X.constants) ∧ "+
				"finite(X.constants)",
			By(
				M,
				closed,
				fieldK,
				smooth,
				curve_constant_extension.SmoothCurveRegular.At(ops, K, k, A0, A1, A01, t),
				curve_constant_extension.CurveChartsInField.At(ops, K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(baseField, k, A0, A1, A01, t)))
		_, choice := a.ObtainChosen(
			"the composite with the closed constants has a Frobenius over K",
			"∃p:permutation(A). "+
				"    p ∈ field_automorphisms(X.ambient, X.functions, «geometricField») ∧ "+
				"    (∀c:A. "+
				"        c ∈ algebraic_elements(X.ambient, X.constants) ⇒ "+
				"        permutation_map(p, c) = monoid_pow(X.ambient.mul, X.ambient.one, c, card(X.constants)))",
			closed,
			regular,
			constant_twist.ClosedConstantFrobeniusExists.Read(M).At(k, K))
		chosen := a.Have(
			"the definition chooses it",
			"geometric_frobenius(X.ambient, X.functions, X.constants) ∈ "+
				"field_automorphisms(X.ambient, X.functions, «geometricField») ∧ "+
				"(∀c:A. "+
				"    c ∈ algebraic_elements(X.ambient, X.constants) ⇒ "+
				"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), c) = "+
				"    monoid_pow(X.ambient.mul, X.ambient.one, c, card(X.constants)))",
			By(choice, GeometricFrobeniusDef.At(ops, K, k)))
		unique := a.Have(
			"and there is no other",
			Statement{
				Binders: "∀p:permutation(A).",
				Hypotheses: []string{
					"p ∈ field_automorphisms(X.ambient, X.functions, «geometricField»)",
					"∀c:A. " +
						"    c ∈ algebraic_elements(X.ambient, X.constants) ⇒ " +
						"    permutation_map(p, c) = monoid_pow(X.ambient.mul, X.ambient.one, c, card(X.constants))",
				},
				Conclusion: "p = geometric_frobenius(X.ambient, X.functions, X.constants)",
			},
			By(M, fieldK, chosen, At(constant_twist.ClosedConstantFrobeniusUnique, ops, k, K)))
		permutes := a.Have(
			"it maps the closed constants onto themselves",
			"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), "+
				"    algebraic_elements(X.ambient, X.constants)) = "+
				"algebraic_elements(X.ambient, X.constants)",
			By(
				closed,
				regular,
				chosen,
				constant_twist.ClosedConstantFrobeniusRestricts.Read(M).At(k, K, frobenius)))
		constantField := a.Have(
			"the closed constants are a subfield",
			"subfield(X.ambient, algebraic_elements(X.ambient, X.constants))",
			By(regular, algebraic_element.AlgebraicElementsSubfield.Read(M).At(k)))
		composite := a.Have(
			"the composite of K with the closed constants is a subfield holding K, and a module over them",
			"subfield(X.ambient, «geometricField») ∧ "+
				"X.functions ⊆ «geometricField» ∧ "+
				"submodule(restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants)), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    «geometricField»)",
			By(
				M,
				fieldK,
				constantField,
				constant_composite.ConstantCompositeSubfield.At(ops, K, closure),
				field.SubfieldSubring.At(ops, geometric),
				fractional_ideal.SubringSubmodule.At(ops, closure, geometric)))
		spans := a.Have(
			"the Frobenius maps the span of every subring of K over the closed constants onto itself",
			Statement{
				Binders:    "∀S:set(A).",
				Hypotheses: []string{"subring(field_ring(X.ambient), S)", "S ⊆ X.functions"},
				Conclusion: "image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), " +
					"    constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), S)) = " +
					"constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), S)",
			},
			Derive(func(b *Argument) {
				S := b.FixAs[Set[A]]("S")
				subring := b.Assume()
				C := b.TermAs[Set[A]](
					"constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), S)")
				inside := b.Have(
					"S lies in the composite",
					"S ⊆ «geometricField»",
					BySets(subring, composite))
				span := b.Have(
					"so its span is a subring of M inside the composite",
					"subring(field_ring(X.ambient), "+
						"    constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), S)) ∧ "+
						"constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), S) ⊆ "+
						"«geometricField»",
					By(
						M,
						constantField,
						composite,
						subring,
						inside,
						constant_field_extension.ConstantChartSubring.At(ops, closure, S),
						constant_field_extension.ConstantChartLeast.At(
							b.TermAs[RingOps[A]]("field_ring(X.ambient)"), closure, S, geometric)))
				restriction := b.Have(
					"the Frobenius is a ring homomorphism on it",
					"ring_homomorphism(restrict_ring(field_ring(X.ambient), "+
						"        constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), S)), "+
						"    field_ring(X.ambient), "+
						"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)))",
					By(
						composite,
						chosen,
						span,
						field_automorphism.AutomorphismSubringHomomorphism.Read(M).At(K, geometric, C, frobenius)))
				fixed := b.Have(
					"it fixes S, a subset of K",
					"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), S) = S",
					BySets(chosen, subring, field_automorphism.FieldAutomorphismsDef.At(ops, K, geometric)))
				b.Show(
					"it maps the closed constants and S onto themselves, so their span",
					By(
						M,
						constantField,
						subring,
						restriction,
						permutes,
						fixed,
						constant_field_extension.ConstantChartInvariant.Read(M).At(
							closure,
							S,
							b.TermAs[Fun[A, A]]("permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants))"))))
			}))
		charts := a.Have(
			"the three geometric charts are such spans, of the charts of K, so it keeps them",
			"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), "+
				"    «geometricChart0») = "+
				"«geometricChart0» ∧ "+
				"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), "+
				"    «geometricChart1») = "+
				"«geometricChart1» ∧ "+
				"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), "+
				"    «geometricOverlap») = "+
				"«geometricOverlap»",
			By(
				M,
				fieldK,
				smooth,
				spans,
				smooth_curve.SmoothFiniteFieldCurveDef.At(baseField, k, A0, A1, A01, t),
				algebraic_curve.CurveOverLineChartsInField.At(ops, K, k, A0, A1, A01, t)))
		fixedFields := a.Have(
			"the field its r-th power fixes is the level r",
			"∀r:num. 0 < r ⇒ fixed_field(«geometricField», {«frobeniusPower»(r)}) = «levelField»(r)",
			By(
				M,
				closed,
				regular,
				chosen,
				At(constant_twist.ClosedConstantFrobeniusFixedField, ops, k, K, frobenius)))
		a.Show(
			"collect the choice, its uniqueness, the charts and the fixed fields",
			By(chosen, unique, charts, fixedFields))
	}),
})}

// GeometricFrobeniusChartAutomorphism — the Frobenius of the geometric
// curve is a chart automorphism of the geometric function field: an
// automorphism of the geometric field over K, so a ring automorphism of it
// (field_automorphism.AutomorphismRingIsomorphism), that keeps the two
// geometric charts and their overlap (GeometricFrobenius).
var GeometricFrobeniusChartAutomorphism = geometricFrobeniusChartAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "GeometricFrobeniusChartAutomorphism",
	Key:  "prop_a720217987ec7cc9",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "chart_automorphism(«geometricFunctionField», " +
			"    «geometricChart0», " +
			"    «geometricChart1», " +
			"    «geometricOverlap», " +
			"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)))",
	},
		func(
			a *Argument,
			x Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			K := curveX.Functions
			geometricField := a.TermAs[Set[A]]("«geometricField»")
			subfieldG := readGeometricCurve(a, x).subfield
			a.Show(
				"an automorphism of the geometric field over K is a ring automorphism "+
					"of it, and the Frobenius keeps the two charts and the overlap",
				By(
					curveX.Ambient,
					subfieldG,
					GeometricFrobenius.Read(x),
					field_automorphism.AutomorphismRingIsomorphism.At(
						a.TermAs[FieldOps[A]]("X.ambient"),
						K,
						geometricField,
						a.TermAs[field_automorphism.Permutation[A]](
							"geometric_frobenius(X.ambient, X.functions, X.constants)")),
					invertible_lattice_pair.ChartAutomorphismDef.At(
						a.TermAs[FieldOps[A]]("«geometricFunctionField»"),
						a.TermAs[Set[A]]("«geometricChart0»"),
						a.TermAs[Set[A]]("«geometricChart1»"),
						a.TermAs[Set[A]]("«geometricOverlap»"),
						a.TermAs[Fun[A, A]]("permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants))"))))
		}),
})}

// FrobeniusPowersOnClasses — the r-th power of the Frobenius acts on classes of
// pairs as the r-th iterate of the Frobenius's action; iterating the action of
// the a-th power n times is the action of the (a·n)-th power; and a class the
// a-th power fixes, every multiple of a fixes. Transporting pairs along maps
// of the field respects composition and the identity, so the action of
// permutations on classes does, and the power of the Frobenius is its iterate.
var FrobeniusPowersOnClasses = frobeniusPowersOnClassesThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusPowersOnClasses",
	Key:  "prop_18398db98cbde126",
	Build: family.Theorem(Statement{
		Binders: "∀X:curve_model(A).",
		Conclusion: "(∀n:num. ∀C:set(prod(set(A), set(A))). " +
			"    «frobeniusPowerOnClasses»(n, C) = function_iterate(«frobeniusOnClasses», n, C)) ∧ " +
			"(∀a n:num. ∀C:set(prod(set(A), set(A))). " +
			"    function_iterate(«frobeniusPowerOnClasses»(a), n, C) = " +
			"    «frobeniusPowerOnClasses»(a * n, C)) ∧ " +
			"(∀a n:num. ∀C:set(prod(set(A), set(A))). " +
			"    «frobeniusPowerOnClasses»(a, C) = C ⇒ «frobeniusPowerOnClasses»(a * n, C) = C)",
		Abbrev: Abbrev{
			// The action of a permutation of the field on classes of pairs.
			{Name: "classAction", Text: "λp:permutation(A). image(lattice_pair_image(permutation_map(p)))"},
		},
	}, func(a *Argument, X *Expr[smooth_curve.CurveModel[A]]) {
		pairPoint := a.Have(
			"transport of a pair respects composition",
			"∀f g:(A → A). ∀P:prod(set(A), set(A)). "+
				"    lattice_pair_image(f ∘ g, P) = (lattice_pair_image(f) ∘ lattice_pair_image(g))(P)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, A]]("f")
				b.FixAs[Fun[A, A]]("g")
				b.FixAs[Prod[Set[A], Set[A]]]("P")
				b.Do(Simp(
					Fwd(invertible_lattice_pair.LatticePairImageDef),
					Fwd(functions.ComposeApply)), Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
				compose := b.Have(
					"write the composite as a single function",
					"(λx:A. f(g(x))) = f ∘ g",
					Funext(),
					Simp(Fwd(functions.ComposeApply)),
					Basic())
				b.Show(
					"compose the direct images on the two charts",
					Simp(Fwd(compose), Fwd(set_image.ImageCompose)),
					Refl())
			}))
		pairCompose := a.Have(
			"composition of maps gives composition of pair transports",
			"∀f g:(A → A). lattice_pair_image(f ∘ g) = lattice_pair_image(f) ∘ lattice_pair_image(g)",
			Derive(func(b *Argument) {
				f, g := b.FixAs[Fun[A, A]]("f"), b.FixAs[Fun[A, A]]("g")
				b.Show(
					"evaluate at each pair",
					Funext(),
					By(pairPoint.At(f, g)))
			}))
		pairIdentity := a.Have(
			"the identity fixes each pair",
			"lattice_pair_image(λx:A. x) = (λP:prod(set(A), set(A)). P)",
			Funext(),
			Simp(Fwd(invertible_lattice_pair.LatticePairImageDef), Fwd(set_image.ImageIdentity)),
			By(pairs.PairEta))
		permutationCompose := a.Have(
			"the map of a product of permutations is their composite",
			"∀p q:permutation(A). "+
				"    permutation_map(permutation_compose(p, q)) = permutation_map(p) ∘ permutation_map(q)",
			Derive(func(b *Argument) {
				b.FixAs[symmetric_group.Permutation[A]]("p")
				b.FixAs[symmetric_group.Permutation[A]]("q")
				b.Show(
					"apply the product to a point",
					Funext(),
					Simp(Fwd(functions.ComposeApply), Fwd(symmetric_group.MapCompose)),
					Basic())
			}))
		permutationIdentity := a.Have(
			"the map of the identity permutation is the identity",
			"permutation_map(permutation_identity⟨A:A⟩) = (λx:A. x)",
			Funext(),
			Simp(Fwd(symmetric_group.MapIdentity)),
			Basic())
		compose := a.Have(
			"the action on classes respects multiplication of permutations",
			"∀p q:permutation(A). ∀C:set(prod(set(A), set(A))). "+
				"    «classAction»(permutation_compose(p, q), C) = «classAction»(p, «classAction»(q, C))",
			Derive(func(b *Argument) {
				b.FixAs[symmetric_group.Permutation[A]]("p")
				b.FixAs[symmetric_group.Permutation[A]]("q")
				b.FixAs[picZeroClass]("C")
				b.Show(
					"compose the direct images of sets of pairs",
					Simp(Fwd(permutationCompose), Fwd(pairCompose), Fwd(set_image.ImageCompose)),
					Basic())
			}))
		identity := a.Have(
			"the identity permutation fixes each class",
			"∀C:set(prod(set(A), set(A))). «classAction»(permutation_identity⟨A:A⟩, C) = C",
			Derive(func(b *Argument) {
				b.FixAs[picZeroClass]("C")
				b.Show(
					"take the image under the identity",
					Simp(Fwd(permutationIdentity), Fwd(pairIdentity), Fwd(set_image.ImageIdentity)),
					Basic())
			}))
		action := a.Have(
			"the geometric action of each Frobenius power is its iterate on classes",
			"∀n:num. ∀C:set(prod(set(A), set(A))). "+
				"    «frobeniusPowerOnClasses»(n, C) = function_iterate(«frobeniusOnClasses», n, C)",
			Derive(func(b *Argument) {
				b.Induct("n")
				b.Base(
					"the zeroth power fixes every class",
					func(c *Argument) {
						C := c.FixAs[picZeroClass]("C")
						c.Show(
							"apply the identity",
							Simp(Fwd(symmetric_group.PermutationPowDef), Fwd(nat_arith.FunctionIterateZero)),
							By(identity.At(C)))
					})
				b.Step(
					"apply Frobenius once more",
					func(c *Argument, ih Fact) {
						c.StepArgs("i")
						C := c.FixAs[picZeroClass]("C")
						c.Do(Simp(Fwd(symmetric_group.PermutationPowDef), Fwd(nat_arith.FunctionIterateSuc)))
						c.Show(
							"use the permutation product and the induction hypothesis",
							By(
								compose.At(
									c.TermAs[symmetric_group.Permutation[A]](
										"geometric_frobenius(X.ambient, X.functions, X.constants)"),
									c.TermAs[symmetric_group.Permutation[A]]("«frobeniusPower»(i)"),
									C),
								ih.At(C)))
					})
			}))
		add := a.Have(
			"adding exponents composes the actions",
			"∀a b:num. ∀C:set(prod(set(A), set(A))). "+
				"    «frobeniusPowerOnClasses»(a + b, C) = "+
				"    «frobeniusPowerOnClasses»(a, «frobeniusPowerOnClasses»(b, C))",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("a"), b.FixAs[Nat]("b")
				C := b.FixAs[picZeroClass]("C")
				b.Show(
					"split the power of the permutation",
					By(
						compose.At(
							b.TermAs[symmetric_group.Permutation[A]]("«frobeniusPower»(a)"),
							b.TermAs[symmetric_group.Permutation[A]]("«frobeniusPower»(b)"),
							C),
						symmetric_group.PermutationPowerAdd.At(
							b.TermAs[symmetric_group.Permutation[A]](
								"geometric_frobenius(X.ambient, X.functions, X.constants)"),
							i,
							j)))
			}))
		product := a.Have(
			"iterating the action of the a-th power multiplies exponents",
			"∀a n:num. ∀C:set(prod(set(A), set(A))). "+
				"    function_iterate(«frobeniusPowerOnClasses»(a), n, C) = «frobeniusPowerOnClasses»(a * n, C)",
			Derive(func(b *Argument) {
				i, n := b.FixAs[Nat]("a"), b.FixAs[Nat]("n")
				C := b.FixAs[picZeroClass]("C")
				b.Induct(n)
				b.Base(
					"the zeroth iterate is the identity",
					Simp(
						Fwd(nat_arith.MulZero),
						Fwd(symmetric_group.PermutationPowDef),
						Fwd(nat_arith.FunctionIterateZero)),
					By(Normalized, identity.At(C)))
				b.Step(
					"add one copy of a",
					func(c *Argument, ih Fact) {
						c.StepArgs("i")
						c.Do(Simp(Fwd(nat_arith.MulSuc), Fwd(nat_arith.FunctionIterateSuc)))
						c.Show(
							"compose the a-th and the (a times n)-th actions",
							By(ih, add.At(i, c.TermAs[Nat]("a * i"), C)))
					})
			}))
		fixed := a.Have(
			"a period remains a period after multiplication",
			Statement{
				Binders:    "∀a n:num. ∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"«frobeniusPowerOnClasses»(a, C) = C"},
				Conclusion: "«frobeniusPowerOnClasses»(a * n, C) = C",
			},
			Derive(func(b *Argument) {
				i, n := b.FixAs[Nat]("a"), b.FixAs[Nat]("n")
				C := b.FixAs[picZeroClass]("C")
				period := b.Assume()
				b.Induct(n)
				b.Base(
					"every class is fixed at exponent zero",
					Simp(Fwd(nat_arith.MulZero), Fwd(symmetric_group.PermutationPowDef)),
					By(identity.At(C)))
				b.Step(
					"both successive powers fix the class",
					func(c *Argument, ih Fact) {
						c.StepArgs("i")
						c.Show(
							"add the periods",
							Simp(Fwd(nat_arith.MulSuc)),
							By(period, ih, add.At(i, c.TermAs[Nat]("a * i"), C)))
					})
			}))
		a.Show(
			"the three facts about the powers of the Frobenius on classes",
			By(action, product, fixed))
	}),
})}
