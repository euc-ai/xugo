// frobenius_descent.go — Galois descent along the Frobenius: a subspace of the
// geometric field over the closed constants that the Frobenius maps into
// itself is the closed span of its trace on K.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_galois"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/constant_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricChartDescent — a subspace N of the geometric field over the closed
// constants that the Frobenius maps into itself is the closed span of its trace
// N ∩ K. A vector x of N lies in some level field, and N meets that level field
// in a subspace over the constants of the level; every automorphism of the
// level field over K is a power of the Frobenius there
// (constant_twist.ConstantFrobeniusGenerator), so it maps that subspace into
// itself, which is then the span of its trace on K over the constants of the
// level (constant_galois.ConstantStableSubspace).
var GeometricChartDescent = geometricChartDescentThm{family.Add(registry.ProofEntry{
	Name: "GeometricChartDescent",
	Key:  "prop_42a62f24f002be65",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀N:set(A).",
		Hypotheses: []string{
			"N ⊆ «geometricField»",
			"submodule(restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants)), " +
				"    regular_module(field_ring(X.ambient)), " +
				"    N)",
			"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), N) ⊆ N",
		},
		Conclusion: "«closedSpan»(N ∩ X.functions) = N",
	}, func(
		a *Argument,
		x Fact,
		N *Expr[Set[A]],
		inField, space, stable Fact,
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
		ring := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		closure := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		trace := a.TermAs[Set[A]]("N ∩ X.functions")
		frobenius := a.TermAs[symmetric_group.Permutation[A]](
			"geometric_frobenius(X.ambient, X.functions, X.constants)")
		base := a.Have(
			"K is regular over its finite constants, whose closed constants form a subfield",
			"regular_function_field(X.ambient, X.constants, X.functions) ∧ "+
				"subfield(X.ambient, X.constants) ∧ "+
				"finite(X.constants) ∧ "+
				"subfield(X.ambient, algebraic_elements(X.ambient, X.constants))",
			By(
				fieldK,
				smooth,
				curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t),
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(k)))
		within := a.Have(
			"N holds the closed span of N ∩ X.functions",
			"«closedSpan»(N ∩ X.functions) ⊆ N",
			By(
				space,
				set_order.InterSubset.At(N, K),
				constant_field_extension.ConstantChartLeast.At(ring, closure, trace, N)))
		frob := a.Have(
			"σ is an automorphism of the geometric field over K, the card(k)-th power on the closed constants",
			"geometric_frobenius(X.ambient, X.functions, X.constants) ∈ "+
				"field_automorphisms(X.ambient, X.functions, «geometricField») ∧ "+
				"(∀c:A. "+
				"    c ∈ algebraic_elements(X.ambient, X.constants) ⇒ "+
				"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), c) = "+
				"    monoid_pow(X.ambient.mul, X.ambient.one, c, card(X.constants)))",
			By(GeometricFrobenius.Read(x)))
		levels := a.Have(
			"the geometric field is the union of the level fields",
			"«geometricField» = ⋃{«levelField»(r) | r:num | 0 < r}",
			By(GeometricCurveFiniteLevel.Read(x)))
		covers := a.Have(
			"each vector of N lies in the closed span of N ∩ X.functions",
			"∀x:A. x ∈ N ⇒ x ∈ «closedSpan»(N ∩ X.functions)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				inN := b.Assume()
				s, level := b.ObtainAs[Nat](
					"x lies in some level field",
					"∃s:num. 0 < s ∧ x ∈ «levelField»(s)",
					BySets(inN, inField, levels))
				levelField, levelConstants :=
					b.TermAs[Set[A]]("«levelField»(s)"), b.TermAs[Set[A]]("«levelConstants»(s)")
				part := b.TermAs[Set[A]]("N ∩ «levelField»(s)")
				p, restricts := b.ObtainAs[symmetric_group.Permutation[A]](
					"σ agrees on the level field with an automorphism p of it "+
						"over K, the card(k)-th power on the constants of the level",
					"∃p:permutation(A). "+
						"    p ∈ field_automorphisms(X.ambient, X.functions, «levelField»(s)) ∧ "+
						"    (∀c:A. "+
						"        c ∈ «levelConstants»(s) ⇒ "+
						"        permutation_map(p, c) = "+
						"        monoid_pow(X.ambient.mul, X.ambient.one, c, card(X.constants))) ∧ "+
						"    (∀y:A. "+
						"        y ∈ «levelField»(s) ⇒ "+
						"        permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), y) = "+
						"        permutation_map(p, y))",
					By(
						closed,
						base,
						frob,
						level,
						constant_twist.ClosedConstantFrobeniusRestricts.Read(M).At(k, K, frobenius)))
				generator := b.Have(
					"the powers of p below s are the automorphisms of the level field over K",
					"{permutation_pow(p, j) | j:num | j < s} = "+
						"field_automorphisms(X.ambient, X.functions, «levelField»(s))",
					By(
						closed,
						base,
						level,
						restricts,
						constant_twist.ConstantFrobeniusGenerator.Read(M).At(k, K, s, p)))
				fields := b.Have(
					"the constants of the level form a subfield inside the closed "+
						"constants, and the level field is a subfield holding them and K",
					"subfield(X.ambient, «levelConstants»(s)) ∧ "+
						"«levelConstants»(s) ⊆ algebraic_elements(X.ambient, X.constants) ∧ "+
						"subfield(X.ambient, «levelField»(s)) ∧ "+
						"«levelConstants»(s) ⊆ «levelField»(s) ∧ "+
						"X.functions ⊆ «levelField»(s)",
					By(
						closed,
						fieldK,
						base,
						level,
						finite_field.FiniteConstantsSubfield.Read(M).At(k, s),
						finite_field.FiniteConstantsInClosure.Read(M).At(k, s),
						constant_composite.ConstantCompositeSubfield.Read(M).At(K, levelConstants)))
				autos := b.TermAs[Set[symmetric_group.Permutation[A]]](
					"field_automorphisms(X.ambient, X.functions, «levelField»(s))")
				pKeeps := b.Have(
					"p maps the level field into itself",
					"∀y:A. y ∈ «levelField»(s) ⇒ permutation_map(p, y) ∈ «levelField»(s)",
					By(restricts, field_automorphism.AutomorphismMapsInto.Inst[A]().At(ops, K, levelField, p)))
				keeps := b.Have(
					"every automorphism of the level field over X.functions maps N ∩ «levelField»(s) into itself",
					Statement{
						Binders: "∀g:permutation(A). ∀y:A.",
						Hypotheses: []string{
							"g ∈ field_automorphisms(X.ambient, X.functions, «levelField»(s))",
							"y ∈ N ∩ «levelField»(s)",
						},
						Conclusion: "permutation_map(g, y) ∈ N ∩ «levelField»(s)",
					},
					Derive(func(c *Argument) {
						c.FixAs[symmetric_group.Permutation[A]]("g")
						y := c.FixAs[A]("y")
						given := c.Assume()
						j, power := c.ObtainAs[Nat](
							"g is a power of p",
							"∃j:num. j < s ∧ g = permutation_pow(p, j)",
							BySets(given, generator))
						pPower := c.TermAs[symmetric_group.Permutation[A]]("permutation_pow(p, j)")
						yIn := c.Have(
							"y lies in N and in the level field",
							"y ∈ N ∧ y ∈ «levelField»(s)",
							BySets(given))
						agree := c.Have(
							"on the level field the j-th power of p is that of σ",
							"permutation_map(permutation_pow(geometric_frobenius(X.ambient, X.functions, X.constants), j), "+
								"    y) = "+
								"permutation_map(permutation_pow(p, j), y)",
							By(
								yIn,
								restricts,
								pKeeps,
								symmetric_group.PermutationPowersAgree.At(frobenius, p, levelField, j, y)))
						inN := c.Have(
							"the powers of σ map N into itself",
							"permutation_map(permutation_pow(geometric_frobenius(X.ambient, X.functions, X.constants), j), "+
								"    y) ∈ "+
								"N",
							BySets(yIn, stable, symmetric_group.PermutationPowerMapsInto.At(frobenius, N, j)))
						inLevel := c.Have(
							"the powers of p map the level field into itself",
							"permutation_map(permutation_pow(p, j), y) ∈ «levelField»(s)",
							By(
								yIn,
								restricts,
								field_automorphism.AutomorphismsSubgroup.Read(M).At(K, levelField),
								At(symmetric_group.PermutationPowerIn, autos, p, j),
								field_automorphism.AutomorphismMapsInto.At(ops, K, levelField, pPower, y)))
						c.Show(
							"so g(y) lies in N and in the level field",
							BySets(power, agree, inN, inLevel))
					}))
				levelScalars := b.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), «levelConstants»(s))")
				ambient := b.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(X.ambient))")
				scalars := b.Have(
					"the constants of the level are among the closed constants",
					"restrict_ring(field_ring(X.ambient), «levelConstants»(s)).carrier ⊆ "+
						"restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants)).carrier",
					By(
						fields,
						module_record.RestrictRingDef.At(ring, levelConstants),
						module_record.RestrictRingDef.At(ring, closure)))
				overLevel := b.Have(
					"N and the level field are subspaces over the constants of the level",
					"submodule(restrict_ring(field_ring(X.ambient), «levelConstants»(s)), "+
						"    regular_module(field_ring(X.ambient)), "+
						"    N) ∧ "+
						"submodule(restrict_ring(field_ring(X.ambient), «levelConstants»(s)), "+
						"    regular_module(field_ring(X.ambient)), "+
						"    «levelField»(s))",
					By(
						M,
						space,
						scalars,
						fields,
						field.SubfieldSubring.At(ops, levelField),
						submodule.SubmoduleRestrictScalars.At(
							b.TermAs[RingOps[A]](
								"restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants))"),
							ambient,
							N,
							levelScalars),
						fractional_ideal.SubringSubmodule.At(ops, levelConstants, levelField)))
				subspace := b.Have(
					"so is their intersection",
					"submodule(restrict_ring(field_ring(X.ambient), «levelConstants»(s)), "+
						"    regular_module(field_ring(X.ambient)), "+
						"    N ∩ «levelField»(s))",
					By(overLevel, submodule.SubmoduleInter.At(levelScalars, ambient, N, levelField)))
				descends := b.Have(
					"so it is the span over the constants of the level of its trace on K",
					"constant_chart(field_ring(X.ambient), "+
						"    «levelConstants»(s), "+
						"    (N ∩ «levelField»(s)) ∩ X.functions) = "+
						"N ∩ «levelField»(s)",
					By(
						closed,
						base,
						level,
						subspace,
						keeps,
						set_order.InterSubset.At(part, K),
						constant_galois.ConstantStableSubspace.Read(M).At(K, k, s, part)))
				inPart := b.Have(
					"x lies in N ∩ «levelField»(s)",
					"x ∈ N ∩ «levelField»(s)",
					BySets(inN, level))
				sameTrace := b.Have(
					"whose trace on K is that of N, as K lies in the level field",
					"(N ∩ «levelField»(s)) ∩ X.functions = N ∩ X.functions",
					BySets(fields))
				levelSpan := b.Have(
					"so x lies in the span of N ∩ X.functions over the constants of the level",
					"x ∈ constant_chart(field_ring(X.ambient), «levelConstants»(s), N ∩ X.functions)",
					By(inPart, descends, sameTrace))
				b.Show(
					"which lies inside the closed span of N ∩ X.functions",
					BySets(
						levelSpan,
						fields,
						constant_field_extension.ConstantChartScalarMono.At(ring, levelConstants, closure, trace)))
			}))
		a.Show(
			"the two inclusions",
			BySets(within, covers))
	}),
})}
