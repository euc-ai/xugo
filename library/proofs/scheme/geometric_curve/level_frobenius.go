// level_frobenius.go — the r-th power of the Frobenius at the level r: it is
// the Frobenius of the level, and it fixes the extension of every pair of the
// level.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/constant_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// LevelFrobenius — the Frobenius of the level r is the r-th power of the
// Frobenius of the curve. The level is a smooth curve over its constants of
// card(k)^r elements whose geometric curve is the geometric curve of X
// (FiniteLevelCurve); σʳ is an automorphism of the geometric field fixing the
// level field (GeometricFrobenius) and raises each closed constant to the power
// card(k)^r, so it is the automorphism the definition chooses at the level.
var LevelFrobenius = levelFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "LevelFrobenius",
	Key:  "prop_53cba3093a50feb7",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀r:num.",
		Hypotheses: []string{
			"0 < r",
		},
		Conclusion: "geometric_frobenius(X.ambient, «levelField»(r), «levelConstants»(r)) = " +
			"«frobeniusPower»(r)",
	}, func(
		a *Argument,
		x Fact,
		r *Expr[Nat],
		positive Fact,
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
		closure := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		geometric := a.TermAs[Set[A]]("«geometricField»")
		levelConstants := a.TermAs[Set[A]]("«levelConstants»(r)")
		frobenius := a.TermAs[symmetric_group.Permutation[A]](
			"geometric_frobenius(X.ambient, X.functions, X.constants)")
		base := a.Have(
			"the constants of X form a finite subfield, whose closed constants form a subfield",
			"subfield(X.ambient, X.constants) ∧ "+
				"finite(X.constants) ∧ "+
				"subfield(X.ambient, algebraic_elements(X.ambient, X.constants))",
			By(
				fieldK,
				smooth,
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(k)))
		level := a.Have(
			"the level is a smooth curve over its constants, of card(k)^r "+
				"elements, whose closed constants and geometric field are those of X",
			"subfield(X.ambient, «levelField»(r)) ∧ "+
				"«levelCurve»(r) ∧ "+
				"card(«levelConstants»(r)) = card(X.constants) ^ r ∧ "+
				"algebraic_elements(X.ambient, «levelConstants»(r)) = "+
				"algebraic_elements(X.ambient, X.constants) ∧ "+
				"constant_composite(X.ambient, «levelField»(r), algebraic_elements(X.ambient, X.constants)) = "+
				"«geometricField»",
			By(
				closed,
				fieldK,
				smooth,
				positive,
				base,
				FiniteLevelCurve.Read(x).At(r),
				finite_field.FiniteConstantsSubfield.Read(M).At(k, r),
				cardinality.HasSizeDef.At(levelConstants, a.TermAs[Nat]("card(X.constants) ^ r"))))
		frob := a.Have(
			"σ is an automorphism of the geometric field over K, the card(k)-th "+
				"power on the closed constants, and σʳ fixes exactly the level field",
			"geometric_frobenius(X.ambient, X.functions, X.constants) ∈ "+
				"field_automorphisms(X.ambient, X.functions, «geometricField») ∧ "+
				"(∀c:A. "+
				"    c ∈ algebraic_elements(X.ambient, X.constants) ⇒ "+
				"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), c) = "+
				"    monoid_pow(X.ambient.mul, X.ambient.one, c, card(X.constants))) ∧ "+
				"fixed_field(«geometricField», {«frobeniusPower»(r)}) = «levelField»(r)",
			By(closed, fieldK, smooth, positive, GeometricFrobenius.Read(x)))
		inGroup := a.Have(
			"σʳ is an automorphism of the geometric field over K",
			"«frobeniusPower»(r) ∈ field_automorphisms(X.ambient, X.functions, «geometricField»)",
			By(
				frob,
				field_automorphism.AutomorphismsSubgroup.Read(M).At(K, geometric),
				At(
					symmetric_group.PermutationPowerIn,
					a.TermAs[Set[symmetric_group.Permutation[A]]](
						"field_automorphisms(X.ambient, X.functions, «geometricField»)"),
					frobenius,
					r)))
		fixes := a.Have(
			"σʳ fixes the level field pointwise",
			"∀x:A. x ∈ «levelField»(r) ⇒ permutation_map(«frobeniusPower»(r), x) = x",
			BySets(
				frob,
				field_automorphism.FixedFieldDef.At(
					geometric, a.TermAs[Set[symmetric_group.Permutation[A]]]("{«frobeniusPower»(r)}"))))
		automorphism := a.Unfolded(inGroup, field_automorphism.FieldAutomorphismsDef)
		overLevel := a.Have(
			"so it is an automorphism of the geometric field over the level field",
			"«frobeniusPower»(r) ∈ field_automorphisms(X.ambient, «levelField»(r), «geometricField»)",
			Unfold(field_automorphism.FieldAutomorphismsDef),
			By(automorphism, fixes))
		raises := a.Have(
			"σʳ raises each closed constant to the power card(k)^r, the size of the level's constants",
			Statement{
				Binders:    "∀c:A.",
				Hypotheses: []string{"c ∈ algebraic_elements(X.ambient, X.constants)"},
				Conclusion: "permutation_map(«frobeniusPower»(r), c) = " +
					"monoid_pow(X.ambient.mul, X.ambient.one, c, card(«levelConstants»(r)))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[A]("c")
				closedC := b.Assume()
				b.Show(
					"r steps of the card(k)-th power",
					By(
						base,
						level,
						frob,
						closedC,
						field.SubfieldSubset.At(b.TermAs[FieldOps[A]]("X.ambient"), closure),
						field.SubfieldPowerIn.Read(M).AsFact().At(closure),
						finite_field.FrobeniusPermutationPower.Read(M).At(
							closure, frobenius, b.TermAs[Nat]("card(X.constants)"), r, c)))
			}))
		unique := a.Have(
			"at the level, the Frobenius is the one automorphism over the level "+
				"field raising the closed constants to the size of the level's constants",
			Statement{
				Binders: "∀p:permutation(A).",
				Hypotheses: []string{
					"p ∈ field_automorphisms(X.ambient, «levelField»(r), «geometricField»)",
					"∀c:A. " +
						"    c ∈ algebraic_elements(X.ambient, X.constants) ⇒ " +
						"    permutation_map(p, c) = " +
						"    monoid_pow(X.ambient.mul, X.ambient.one, c, card(«levelConstants»(r)))",
				},
				Conclusion: "p = geometric_frobenius(X.ambient, «levelField»(r), «levelConstants»(r))",
			},
			By(closed, level, GeometricFrobenius.Read(levelCurve(a, x, positive))))
		a.Show(
			"σʳ is that automorphism",
			By(unique, overLevel, raises))
	}),
})}

// LevelPairFrobeniusFixed — the r-th power of the Frobenius fixes the
// extension to the geometric curve of a pair of subsets of the level field.
// σʳ fixes the level field pointwise and maps the closed constants onto
// themselves, so it maps the span of each component over them onto itself
// (constant_field_extension.ConstantChartImage).
var LevelPairFrobeniusFixed = levelPairFrobeniusFixedThm{family.Add(registry.ProofEntry{
	Name: "LevelPairFrobeniusFixed",
	Key:  "prop_1a96c1d8f6b250d",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀r:num. ∀P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"0 < r",
			"fst(P) ⊆ «levelField»(r)",
			"snd(P) ⊆ «levelField»(r)",
		},
		Conclusion: "lattice_pair_image(permutation_map(«frobeniusPower»(r)), «toGeometricPair»(P)) = " +
			"«toGeometricPair»(P)",
	}, func(
		a *Argument,
		x Fact,
		r *Expr[Nat],
		P *Expr[Prod[Set[A], Set[A]]],
		positive, first, second Fact,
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
		ring := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		closure := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		geometric := a.TermAs[Set[A]]("«geometricField»")
		frobenius := a.TermAs[symmetric_group.Permutation[A]](
			"geometric_frobenius(X.ambient, X.functions, X.constants)")
		power := a.TermAs[symmetric_group.Permutation[A]]("«frobeniusPower»(r)")
		fstP, sndP := a.TermAs[Set[A]]("fst(P)"), a.TermAs[Set[A]]("snd(P)")
		fstSpan, sndSpan :=
			a.TermAs[Set[A]]("«closedSpan»(fst(P))"), a.TermAs[Set[A]]("«closedSpan»(snd(P))")
		fields := a.Have(
			"K is regular over its finite constants, whose closed "+
				"constants lie in the geometric field with the level field",
			"regular_function_field(X.ambient, X.constants, X.functions) ∧ "+
				"finite(X.constants) ∧ "+
				"subfield(X.ambient, algebraic_elements(X.ambient, X.constants)) ∧ "+
				"subfield(X.ambient, «geometricField») ∧ "+
				"algebraic_elements(X.ambient, X.constants) ⊆ «geometricField» ∧ "+
				"«levelField»(r) ⊆ «geometricField»",
			By(
				closed,
				fieldK,
				smooth,
				positive,
				curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t),
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
				constant_composite.ConstantCompositeSubfield.Read(M).At(K, closure),
				FiniteLevelCurve.Read(x).At(r)))
		frob := a.Have(
			"σ is an automorphism of the geometric field over K mapping the "+
				"closed constants onto themselves, and σʳ fixes the level field",
			"geometric_frobenius(X.ambient, X.functions, X.constants) ∈ "+
				"field_automorphisms(X.ambient, X.functions, «geometricField») ∧ "+
				"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), "+
				"    algebraic_elements(X.ambient, X.constants)) = "+
				"algebraic_elements(X.ambient, X.constants) ∧ "+
				"fixed_field(«geometricField», {«frobeniusPower»(r)}) = «levelField»(r)",
			By(
				closed,
				fieldK,
				smooth,
				positive,
				fields,
				GeometricFrobenius.Read(x),
				constant_twist.ClosedConstantFrobeniusRestricts.Read(M).At(k, K, frobenius)))
		autos := a.TermAs[Set[symmetric_group.Permutation[A]]](
			"field_automorphisms(X.ambient, X.functions, «geometricField»)")
		powerData := a.Have(
			"σʳ is an automorphism of the geometric field over K mapping the closed constants onto themselves",
			"«frobeniusPower»(r) ∈ field_automorphisms(X.ambient, X.functions, «geometricField») ∧ "+
				"image(permutation_map(«frobeniusPower»(r)), algebraic_elements(X.ambient, X.constants)) = "+
				"algebraic_elements(X.ambient, X.constants)",
			By(
				frob,
				field_automorphism.AutomorphismsSubgroup.Read(M).At(K, geometric),
				At(symmetric_group.PermutationPowerIn, autos, frobenius, r),
				symmetric_group.PermutationPowerMapsOnto.At(frobenius, closure, r)))
		fixes := a.Have(
			"σʳ fixes the level field pointwise",
			"∀x:A. x ∈ «levelField»(r) ⇒ permutation_map(«frobeniusPower»(r), x) = x",
			BySets(
				frob,
				field_automorphism.FixedFieldDef.At(
					geometric, a.TermAs[Set[symmetric_group.Permutation[A]]]("{«frobeniusPower»(r)}"))))
		components := a.Have(
			"so it fixes the components of P, which lie in the geometric field",
			"image(permutation_map(«frobeniusPower»(r)), fst(P)) = fst(P) ∧ "+
				"image(permutation_map(«frobeniusPower»(r)), snd(P)) = snd(P) ∧ "+
				"fst(P) ⊆ «geometricField» ∧ "+
				"snd(P) ⊆ «geometricField»",
			BySets(fixes, first, second, fields))
		spans := a.Have(
			"so σʳ maps the closed span of each component onto itself",
			"image(permutation_map(«frobeniusPower»(r)), «closedSpan»(fst(P))) = «closedSpan»(fst(P)) ∧ "+
				"image(permutation_map(«frobeniusPower»(r)), «closedSpan»(snd(P))) = «closedSpan»(snd(P))",
			By(
				M,
				fields,
				powerData,
				components,
				first,
				second,
				At(
					constant_field_extension.ConstantChartImage,
					a.TermAs[FieldOps[A]]("X.ambient"),
					K,
					geometric,
					closure,
					fstP,
					power),
				At(
					constant_field_extension.ConstantChartImage,
					a.TermAs[FieldOps[A]]("X.ambient"),
					K,
					geometric,
					closure,
					sndP,
					power)))
		a.Show(
			"the extended pair is the pair of the two spans",
			By(
				spans,
				curve_constant_extension.LatticePairConstantExtensionDef.At(ring, closure, P),
				invertible_lattice_pair.LatticePairImageDef.At(
					a.TermAs[Fun[A, A]]("permutation_map(«frobeniusPower»(r))"),
					a.TermAs[Prod[Set[A], Set[A]]]("«toGeometricPair»(P)")),
				pairs.Fst.At(fstSpan, sndSpan),
				pairs.Snd.At(fstSpan, sndSpan)))
	}),
})}
