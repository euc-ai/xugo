// pic_zero_frobenius_fixed.go — the classes of degree zero the powers of the
// Frobenius fix: Hilbert's Theorem 90 on the geometric curve, and the classes
// of the level r as those the r-th power of the Frobenius fixes.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/constant_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricHilbert90 — when the Frobenius σ takes an invertible pair N of the
// geometric curve to a multiple of itself, N = a · σ(N) for a unit a of the
// geometric field, a is σ(b)/b for a unit b of the geometric field. N and a live
// at some level e, so σᵉ fixes N and, unwinding N = a · σ(N), N = w · σᵉ(N) = w · N
// for the twisted norm w of a at e (invertible_lattice_pair.ScaledImagePower). A scalar
// fixing an invertible pair lies in both charts
// (invertible_lattice_pair.ScaleFixedInCharts), whose meet is the closed
// constants, so w is a root of unity, of order dividing some h
// (finite_field.AlgebraicOverFiniteRootOfUnity); at the level e·h the
// Frobenius generates the automorphisms over K, of order e·h, and Hilbert's
// Theorem 90 there (field_automorphism.Hilbert90RootOfUnity) gives b.
var GeometricHilbert90 = geometricHilbert90Thm{family.Add(registry.ProofEntry{
	Name: "GeometricHilbert90",
	Key:  "prop_c0d912e992c9b0f",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀a:A. ∀N:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«geometricInvertible»(N)",
			"a ∈ «geometricField»",
			"a ≠ X.ambient.zero",
			"N = " +
				"lattice_pair_scale(X.ambient.mul, " +
				"    a, " +
				"    lattice_pair_image( " +
				"        permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), N))",
		},
		Conclusion: "∃b:A. " +
			"    b ∈ «geometricField» ∧ " +
			"    b ≠ X.ambient.zero ∧ " +
			"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), b) = a * b",
	}, func(
		arg *Argument,
		x Fact,
		a *Expr[A],
		N *Expr[Prod[Set[A], Set[A]]],
		invertible, aIn, aNonzero, scaled Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(arg, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		ops := arg.TermAs[FieldOps[A]]("X.ambient")
		closure := arg.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		geometric := arg.TermAs[Set[A]]("«geometricField»")
		geometricOps := arg.TermAs[FieldOps[A]]("«geometricFunctionField»")
		chart0, chart1, overlap :=
			arg.TermAs[Set[A]]("«geometricChart0»"),
			arg.TermAs[Set[A]]("«geometricChart1»"),
			arg.TermAs[Set[A]]("«geometricOverlap»")
		frobenius := arg.TermAs[symmetric_group.Permutation[A]](
			"geometric_frobenius(X.ambient, X.functions, X.constants)")
		base := arg.Have(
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
					arg.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(k)))
		data := readGeometricCurve(arg, x)
		frob := arg.Have(
			"σ is an automorphism of the geometric field, and σʳ fixes exactly the level field r",
			"geometric_frobenius(X.ambient, X.functions, X.constants) ∈ "+
				"field_automorphisms(X.ambient, X.functions, «geometricField») ∧ "+
				"(∀c:A. "+
				"    c ∈ algebraic_elements(X.ambient, X.constants) ⇒ "+
				"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), c) = "+
				"    monoid_pow(X.ambient.mul, X.ambient.one, c, card(X.constants))) ∧ "+
				"(∀r:num. 0 < r ⇒ fixed_field(«geometricField», {«frobeniusPower»(r)}) = «levelField»(r))",
			BySets(closed, fieldK, smooth, GeometricFrobenius.Read(x)))
		levels := arg.Have(
			"the geometric field is the union of the level fields, increasing "+
				"along divisibility, and N extends an invertible pair of some level",
			"«geometricField» = ⋃{«levelField»(r) | r:num | 0 < r} ∧ "+
				"(∀r s:num. 0 < r ∧ 0 < s ∧ r ∣ s ⇒ «levelField»(r) ⊆ «levelField»(s)) ∧ "+
				"(∃r:num. ∃P:prod(set(A), set(A)). 0 < r ∧ «levelInvertible»(r, P) ∧ N = «toGeometricPair»(P))",
			By(closed, fieldK, smooth, invertible, GeometricCurveFiniteLevel.Read(x)))
		s, aLevel := arg.ObtainAs[Nat](
			"a lies in some level field",
			"∃s:num. 0 < s ∧ a ∈ «levelField»(s)",
			BySets(aIn, levels))
		r, P, pairLevel := arg.Obtain2As[Nat, Prod[Set[A], Set[A]]](
			"N extends an invertible pair P of some level r",
			"∃r:num. ∃P:prod(set(A), set(A)). 0 < r ∧ «levelInvertible»(r, P) ∧ N = «toGeometricPair»(P)",
			By(levels))
		pairIn := arg.Have(
			"the components of P lie in the level field",
			"fst(P) ⊆ «levelField»(r) ∧ snd(P) ⊆ «levelField»(r)",
			By(
				closed,
				fieldK,
				smooth,
				pairLevel,
				FiniteLevelCurve.Read(x).At(r),
				field.RestrictFieldDef.At(ops, arg.TermAs[Set[A]]("«levelField»(r)")),
				invertible_lattice_pair.InvertibleChartsInField.At(
					arg.TermAs[FieldOps[A]]("restrict_field(X.ambient, «levelField»(r))"),
					arg.TermAs[Set[A]]("«levelChart0»(r)"),
					arg.TermAs[Set[A]]("«levelChart1»(r)"),
					arg.TermAs[Set[A]]("«levelOverlap»(r)"),
					P)))
		fixedAtR := arg.Have(
			"σʳ fixes N",
			"image(permutation_map(«frobeniusPower»(r)), fst(N)) = fst(N) ∧ "+
				"image(permutation_map(«frobeniusPower»(r)), snd(N)) = snd(N)",
			By(
				M,
				closed,
				fieldK,
				smooth,
				pairLevel,
				pairIn,
				LevelPairFrobeniusFixed.Read(x).At(r, P),
				invertible_lattice_pair.LatticePairImageComponents.At(
					arg.TermAs[Fun[A, A]]("permutation_map(«frobeniusPower»(r))"), N)))
		e := arg.TermAs[Nat]("r * s")
		powerR := arg.TermAs[symmetric_group.Permutation[A]]("«frobeniusPower»(r)")
		positive := arg.Have(
			"the period e = r·s is positive",
			"0 < r * s",
			ByArith(pairLevel, aLevel))
		growsToE := arg.Have(
			"the level field of s lies in that of e, as s divides e",
			"«levelField»(s) ⊆ «levelField»(r * s)",
			By(aLevel, positive, levels, nat_divides.DividesOwnMultiple.At(s, r)))
		aAtE := arg.Have(
			"so a lies in the level field of e",
			"a ∈ «levelField»(r * s)",
			BySets(aLevel, growsToE))
		fixedAtE := arg.Have(
			"σᵉ, the s-th power of σʳ, fixes N",
			"lattice_pair_image(permutation_map(«frobeniusPower»(r * s)), N) = N",
			By(
				fixedAtR,
				symmetric_group.PermutationPowerMul.At(frobenius, r, s),
				symmetric_group.PermutationPowerMapsOnto.At(powerR, arg.TermAs[Set[A]]("fst(N)"), s),
				symmetric_group.PermutationPowerMapsOnto.At(powerR, arg.TermAs[Set[A]]("snd(N)"), s),
				invertible_lattice_pair.LatticePairImageDef.At(
					arg.TermAs[Fun[A, A]]("permutation_map(«frobeniusPower»(r * s))"), N),
				pairs.PairEta.At(N)))
		norm := arg.TermAs[A](
			"twisted_norm(X.ambient, geometric_frobenius(X.ambient, X.functions, X.constants), a, r * s)")
		inField := arg.Have(
			"N lies in the geometric field",
			"fst(N) ⊆ «geometricField» ∧ snd(N) ⊆ «geometricField»",
			By(
				invertible,
				data.ring,
				data.operations,
				invertible_lattice_pair.InvertibleChartsInField.Read(data.field).At(chart0, chart1, overlap, N)))
		fixedByNorm := arg.Have(
			"unwinding N = a · σ(N) e times, the twisted norm w of a at e fixes N",
			"lattice_pair_scale(X.ambient.mul, "+
				"    twisted_norm(X.ambient, "+
				"        geometric_frobenius(X.ambient, X.functions, X.constants), "+
				"        a, "+
				"        r * s), "+
				"    N) = "+
				"N ∧ "+
				"twisted_norm(X.ambient, geometric_frobenius(X.ambient, X.functions, X.constants), a, r * s) ∈ "+
				"«geometricField»",
			By(
				data.subfield,
				frob,
				aIn,
				inField,
				scaled,
				fixedAtE,
				invertible_lattice_pair.ScaledImagePower.Read(M).At(K, geometric, frobenius, a, N, e),
				field_automorphism.TwistedNormIn.Read(M).At(K, geometric, frobenius, a, e)))
		inCharts := arg.Have(
			"a scalar fixing the invertible pair N lies in both geometric charts",
			"twisted_norm(X.ambient, geometric_frobenius(X.ambient, X.functions, X.constants), a, r * s) ∈ "+
				"«geometricChart0» ∩ «geometricChart1»",
			By(
				data.field,
				data.ring,
				data.operations,
				data.overlapInField,
				data.biaffine,
				invertible,
				fixedByNorm,
				invertible_lattice_pair.ScaleFixedInCharts.At(geometricOps, chart0, chart1, overlap, t, norm, N)))
		meet := arg.Have(
			"the geometric charts meet in the closed constants",
			"«geometricChart0» ∩ «geometricChart1» = algebraic_elements(X.ambient, X.constants)",
			By(
				data.line,
				algebraic_curve.CurveOverLineDef.At(geometricOps, closure, t, chart0, chart1, overlap)))
		constant := arg.Have(
			"so w, nonzero, lies in their meet, the closed constants",
			"twisted_norm(X.ambient, geometric_frobenius(X.ambient, X.functions, X.constants), a, r * s) ∈ "+
				"algebraic_elements(X.ambient, X.constants) ∧ "+
				"twisted_norm(X.ambient, geometric_frobenius(X.ambient, X.functions, X.constants), a, r * s) ≠ "+
				"X.ambient.zero",
			By(
				data.subfield,
				meet,
				frob,
				aIn,
				aNonzero,
				inCharts,
				field_automorphism.TwistedNormNonzero.Read(M).At(K, geometric, frobenius, a, e)))
		h, root := arg.ObtainAs[Nat](
			"a nonzero closed constant is a root of unity",
			"∃h:num. "+
				"    0 < h ∧ "+
				"    monoid_pow(X.ambient.mul, "+
				"        X.ambient.one, "+
				"        twisted_norm(X.ambient, "+
				"            geometric_frobenius(X.ambient, X.functions, X.constants), "+
				"            a, "+
				"            r * s), "+
				"        h) = "+
				"    X.ambient.one",
			By(M, base, constant, finite_field.AlgebraicOverFiniteRootOfUnity.Read(M).At(k, norm)))
		eh := arg.TermAs[Nat]("(r * s) * h")
		positiveEH := arg.Have(
			"the level e·h is positive",
			"0 < (r * s) * h",
			ByArith(positive, root))
		levelEH := arg.TermAs[Set[A]]("«levelField»((r * s) * h)")
		p, restricts := arg.ObtainAs[symmetric_group.Permutation[A]](
			"σ agrees on the level field of e·h with an automorphism p of "+
				"it over K, the card(k)-th power on the constants of that level",
			"∃p:permutation(A). "+
				"    p ∈ field_automorphisms(X.ambient, X.functions, «levelField»((r * s) * h)) ∧ "+
				"    (∀c:A. "+
				"        c ∈ «levelConstants»((r * s) * h) ⇒ "+
				"        permutation_map(p, c) = "+
				"        monoid_pow(X.ambient.mul, X.ambient.one, c, card(X.constants))) ∧ "+
				"    (∀y:A. "+
				"        y ∈ «levelField»((r * s) * h) ⇒ "+
				"        permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), y) = "+
				"        permutation_map(p, y))",
			By(
				closed,
				base,
				frob,
				positiveEH,
				constant_twist.ClosedConstantFrobeniusRestricts.Read(M).At(k, K, frobenius)))
		generator := arg.Have(
			"p has order e·h and maps that level field, a subfield inside the geometric field, into itself",
			"permutation_pow(p, (r * s) * h) = permutation_identity ∧ "+
				"permutation_order(p) = (r * s) * h ∧ "+
				"subfield(X.ambient, «levelField»((r * s) * h)) ∧ "+
				"«levelField»((r * s) * h) ⊆ «geometricField» ∧ "+
				"(∀y:A. y ∈ «levelField»((r * s) * h) ⇒ permutation_map(p, y) ∈ «levelField»((r * s) * h))",
			BySets(
				closed,
				fieldK,
				smooth,
				base,
				positiveEH,
				restricts,
				constant_twist.ConstantFrobeniusGenerator.Read(M).At(k, K, eh, p),
				field_automorphism.AutomorphismMapsInto.Inst[A]().At(ops, K, levelEH, p),
				FiniteLevelCurve.Read(x).At(eh)))
		growsToEH := arg.Have(
			"the level field of e lies in that of e·h",
			"«levelField»(r * s) ⊆ «levelField»((r * s) * h)",
			By(positive, positiveEH, levels, nat_divides.DividesOwnMultiple.At(e, h)))
		aAtEH := arg.Have(
			"so a lies in the level field of e·h",
			"a ∈ «levelField»((r * s) * h)",
			BySets(aAtE, growsToEH))
		sigmaFixes := arg.Have(
			"σᵉ fixes a, a member of the level field of e",
			"permutation_map(«frobeniusPower»(r * s), a) = a",
			BySets(
				aAtE,
				positive,
				frob,
				field_automorphism.FixedFieldDef.At(
					geometric, arg.TermAs[Set[symmetric_group.Permutation[A]]]("{«frobeniusPower»(r * s)}"))))
		inLevel := arg.Have(
			"so pᵉ fixes a, as it agrees with σᵉ on the level field of e·h",
			"permutation_map(permutation_pow(p, r * s), a) = a",
			By(
				aAtEH,
				sigmaFixes,
				generator,
				restricts,
				symmetric_group.PermutationPowersAgree.At(frobenius, p, levelEH, e, a)))
		sameNorm := arg.Have(
			"the twisted norms of a along σ and along p agree",
			"twisted_norm(X.ambient, p, a, r * s) = "+
				"twisted_norm(X.ambient, geometric_frobenius(X.ambient, X.functions, X.constants), a, r * s)",
			By(
				M,
				generator,
				restricts,
				aAtEH,
				field_automorphism.TwistedNormAgrees.Read(M).At(K, levelEH, frobenius, p, a, e)))
		b, coboundary := arg.ObtainAs[A](
			"Hilbert's Theorem 90 at that level gives b",
			"∃b:A. b ∈ «levelField»((r * s) * h) ∧ b ≠ X.ambient.zero ∧ permutation_map(p, b) = a * b",
			By(
				M,
				generator,
				restricts,
				positive,
				root,
				aAtEH,
				inLevel,
				aNonzero,
				sameNorm,
				field_automorphism.Hilbert90RootOfUnity.Read(M).At(K, levelEH, p, e, h, a)))
		arg.Take(b)
		arg.Show(
			"σ agrees with p on that level field, inside the geometric field",
			BySets(coboundary, restricts, generator))
	}),
})}

// PicZeroFrobeniusFixed — the classes of degree zero of the level r, read on
// the geometric curve, are exactly the classes of degree zero there that the
// r-th power of the Frobenius fixes. The level r is a curve over a finite field
// with the same geometric curve, whose Frobenius is σʳ (LevelFrobenius), so the
// statement is its own at level one. A class of the level extends a pair of the
// level, which σʳ fixes (LevelPairFrobeniusFixed). Conversely σʳ fixing the
// class of N means N = a · σʳ(N); Hilbert's Theorem 90 (GeometricHilbert90)
// writes a as σʳ(b)/b, so b · N is fixed by σʳ, and it is then the extension of
// the pair of its traces on the level field (FrobeniusFixedPairDescends), whose
// class is the given one.
var PicZeroFrobeniusFixed = picZeroFrobeniusFixedThm{family.Add(registry.ProofEntry{
	Name: "PicZeroFrobeniusFixed",
	Key:  "prop_29d7349f81bc586c",

	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀r:num.",
		Hypotheses: []string{
			"0 < r",
		},
		Conclusion: "image(«toGeometricClass», «levelPicZero»(r).carrier) = " +
			"{C:set(prod(set(A), set(A))) | " +
			"    C ∈ «geometricPicZero».carrier ∧ «frobeniusPowerOnClasses»(r, C) = C}",
	}, func(ctx *Script, headline string) *GoalStackNode {
		levelGeometricCurve := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). ∀r:num.",
			Hypotheses: []string{
				"0 < r",
			},
			Conclusion: "subfield(X.ambient, «levelField»(r)) ∧ " +
				"«levelCurve»(r) ∧ " +
				"«levelOverLine»(r) ∧ " +
				"field_on(restrict_field(X.ambient, «levelField»(r))) ∧ " +
				"field_ring(restrict_field(X.ambient, «levelField»(r))) = «levelRing»(r) ∧ " +
				"algebraic_elements(X.ambient, «levelConstants»(r)) = " +
				"algebraic_elements(X.ambient, X.constants) ∧ " +
				"constant_composite(X.ambient, «levelField»(r), algebraic_elements(X.ambient, X.constants)) = " +
				"«geometricField» ∧ " +
				"«closedSpan»(«levelChart0»(r)) = «geometricChart0» ∧ " +
				"«closedSpan»(«levelChart1»(r)) = «geometricChart1» ∧ " +
				"«closedSpan»(«levelOverlap»(r)) = «geometricOverlap» ∧ " +
				"geometric_frobenius(X.ambient, «levelField»(r), «levelConstants»(r)) = «frobeniusPower»(r)",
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
			charts := a.Have(
				"the charts of X are subrings of its function field",
				"subring(field_ring(X.ambient), X.chart0) ∧ "+
					"subring(field_ring(X.ambient), X.chart1) ∧ "+
					"subring(field_ring(X.ambient), X.overlap) ∧ "+
					"X.chart0 ⊆ X.functions ∧ "+
					"X.chart1 ⊆ X.functions ∧ "+
					"X.overlap ⊆ X.functions",
				By(
					fieldK,
					smooth,
					smooth_curve.SmoothFiniteFieldCurveDef.At(
						a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
					algebraic_curve.CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t)))
			a.Show(
				"the level is a curve over its finite constants whose "+
					"extension to the closed constants is the geometric curve",
				By(
					M,
					closed,
					fieldK,
					smooth,
					positive,
					charts,
					FiniteLevelCurve.Read(x).At(r),
					LevelFrobenius.Read(x).At(r)))
		})

		powerAutomorphism := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). ∀r:num.",
			Conclusion: "«frobeniusPower»(r) ∈ " +
				"field_automorphisms(X.ambient, X.functions, «geometricField») ∧ " +
				"ring_isomorphism(«geometricRing», «geometricRing», permutation_map(«frobeniusPower»(r))) ∧ " +
				"image(permutation_map(«frobeniusPower»(r)), " +
				"    «geometricFunctionField».carrier ∖ {«geometricFunctionField».zero}) = " +
				"«geometricFunctionField».carrier ∖ {«geometricFunctionField».zero}",
		}, func(
			a *Argument,
			x Fact,
			r *Expr[Nat],
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, K := curveX.Ambient, curveX.Functions
			closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
			geometric := a.TermAs[Set[A]]("«geometricField»")
			geometricOps := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(«geometricFunctionField»)")
			power := a.TermAs[symmetric_group.Permutation[A]]("«frobeniusPower»(r)")
			powerMap := a.TermAs[Fun[A, A]]("permutation_map(«frobeniusPower»(r))")
			data := readGeometricCurve(a, x)
			automorphism := a.Have(
				"σʳ is an automorphism of the geometric field over K, and a ring automorphism of it",
				"«frobeniusPower»(r) ∈ field_automorphisms(X.ambient, X.functions, «geometricField») ∧ "+
					"ring_isomorphism(«geometricRing», «geometricRing», permutation_map(«frobeniusPower»(r)))",
				By(
					closed,
					fieldK,
					smooth,
					data.subfield,
					data.ring,
					GeometricFrobenius.Read(x),
					field_automorphism.AutomorphismsSubgroup.Read(M).At(K, geometric),
					At(
						symmetric_group.PermutationPowerIn,
						a.TermAs[Set[symmetric_group.Permutation[A]]](
							"field_automorphisms(X.ambient, X.functions, «geometricField»)"),
						a.TermAs[symmetric_group.Permutation[A]](
							"geometric_frobenius(X.ambient, X.functions, X.constants)"),
						r),
					field_automorphism.AutomorphismRingIsomorphism.Read(M).At(K, geometric, power)))
			a.Show(
				"so σʳ permutes the nonzero members of the geometric field",
				By(
					automorphism,
					data.ring,
					field.FieldRingDef.At(geometricOps),
					ring_homomorphism.IsomorphismNonzeroImage.At(fieldRing, fieldRing, powerMap)))
		})

		levelClassesFixed := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). ∀r:num. ∀Y:set(prod(set(A), set(A))).",
			Hypotheses: []string{
				"0 < r",
				"Y ∈ «levelPicZero»(r).carrier",
			},
			Conclusion: "«toGeometricClass»(Y) ∈ «geometricPicZero».carrier ∧ " +
				"«frobeniusPowerOnClasses»(r, «toGeometricClass»(Y)) = «toGeometricClass»(Y)",
		}, func(
			a *Argument,
			x Fact,
			r *Expr[Nat],
			Y *Expr[Set[Prod[Set[A], Set[A]]]],
			positive, inLevel Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, t := curveX.Ambient, curveX.Coordinate
			closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
			ops := a.TermAs[FieldOps[A]]("X.ambient")
			levelOps := a.TermAs[FieldOps[A]]("restrict_field(X.ambient, «levelField»(r))")
			geometricOps := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
			data := readGeometricCurve(a, x)
			level := GroupPremises(positive, Read(levelGeometricCurve, x).At(r))
			P, pair := a.ObtainAs[Prod[Set[A], Set[A]]](
				"Y is the class of an invertible pair P of the level of degree zero",
				"∃P:prod(set(A), set(A)). "+
					"    «levelInvertible»(r, P) ∧ «levelDegree»(r, P) = &0 ∧ Y = «levelClass»(r, P)",
				By(
					inLevel,
					level,
					curve_degree.CurvePicZeroGroupDef,
					group.GroupCarrierDef,
					curve_degree.InPicZero.At(
						levelOps,
						a.TermAs[Set[A]]("«levelConstants»(r)"),
						a.TermAs[Set[A]]("«levelChart0»(r)"),
						a.TermAs[Set[A]]("«levelChart1»(r)"),
						a.TermAs[Set[A]]("«levelOverlap»(r)"),
						t,
						Y)))
			extension := a.Have(
				"its class extends to the class of the extended pair, of degree zero on the geometric curve",
				"«geometricInvertible»(«toGeometricPair»(P)) ∧ "+
					"«toGeometricClass»(Y) = «geometricClass»(«toGeometricPair»(P)) ∧ "+
					"«toGeometricClass»(Y) ∈ «geometricPicZero».carrier",
				By(
					closed,
					fieldK,
					smooth,
					positive,
					inLevel,
					pair,
					PicZeroExtensionInjective.Read(x).At(r),
					group_homomorphism.MapIn.At(
						a.TermAs[group.GroupOps[Set[Prod[Set[A], Set[A]]]]]("«levelPicZero»(r)"),
						a.TermAs[group.GroupOps[Set[Prod[Set[A], Set[A]]]]]("«geometricPicZero»"),
						a.TermAs[Fun[Set[Prod[Set[A], Set[A]]], Set[Prod[Set[A], Set[A]]]]]("«toGeometricClass»"),
						Y)))
			inField := a.Have(
				"the components of P lie in the level field, and those of its extension in the geometric field",
				"fst(P) ⊆ «levelField»(r) ∧ "+
					"snd(P) ⊆ «levelField»(r) ∧ "+
					"fst(«toGeometricPair»(P)) ⊆ «geometricField» ∧ "+
					"snd(«toGeometricPair»(P)) ⊆ «geometricField»",
				By(
					pair,
					level,
					extension,
					data.field,
					data.ring,
					data.operations,
					field.RestrictFieldDef.At(ops, a.TermAs[Set[A]]("«levelField»(r)")),
					invertible_lattice_pair.InvertibleChartsInField.At(
						levelOps,
						a.TermAs[Set[A]]("«levelChart0»(r)"),
						a.TermAs[Set[A]]("«levelChart1»(r)"),
						a.TermAs[Set[A]]("«levelOverlap»(r)"),
						P),
					invertible_lattice_pair.InvertibleChartsInField.At(
						geometricOps,
						a.TermAs[Set[A]]("«geometricChart0»"),
						a.TermAs[Set[A]]("«geometricChart1»"),
						a.TermAs[Set[A]]("«geometricOverlap»"),
						a.TermAs[Prod[Set[A], Set[A]]]("«toGeometricPair»(P)"))))
			fixedPair := a.Have(
				"σʳ fixes the extended pair",
				"lattice_pair_image(permutation_map(«frobeniusPower»(r)), «toGeometricPair»(P)) = "+
					"«toGeometricPair»(P)",
				By(M, closed, fieldK, smooth, positive, inField, LevelPairFrobeniusFixed.Read(x).At(r, P)))
			sigma := a.Conjuncts(
				GroupPremises(Read(powerAutomorphism, x).At(r)),
				"σʳ is an automorphism of the geometric field over K",
				"a ring automorphism of it",
				"permuting its nonzero members")
			isomorphism, permutesUnits := sigma[1], sigma[2]
			geometricRing := a.TermAs[RingOps[A]]("«geometricRing»")
			powerMap := a.TermAs[Fun[A, A]]("permutation_map(«frobeniusPower»(r))")
			a.Show(
				"σʳ carries the class of a pair to the class of its image, which is the pair",
				By(
					extension,
					fixedPair,
					inField,
					data.field,
					data.ring,
					isomorphism,
					ring_homomorphism.RingIsomorphismDef.At(geometricRing, geometricRing, powerMap),
					permutesUnits,
					curve_degree.PairClassImage.At(
						geometricOps,
						powerMap,
						a.TermAs[Prod[Set[A], Set[A]]]("«toGeometricPair»(P)"))))
		})

		fixedClassesDescend := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). ∀r:num. ∀C:set(prod(set(A), set(A))).",
			Hypotheses: []string{
				"0 < r",
				"C ∈ «geometricPicZero».carrier",
				"«frobeniusPowerOnClasses»(r, C) = C",
			},
			Conclusion: "C ∈ image(«toGeometricClass», «levelPicZero»(r).carrier)",
		}, func(
			a *Argument,
			x Fact,
			r *Expr[Nat],
			C *Expr[Set[Prod[Set[A], Set[A]]]],
			positive, inGeometric, fixed Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, K, t := curveX.Ambient, curveX.Functions, curveX.Coordinate
			closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
			ops := a.TermAs[FieldOps[A]]("X.ambient")
			geometric := a.TermAs[Set[A]]("«geometricField»")
			geometricOps := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
			geometricRing := a.TermAs[RingOps[A]]("«geometricRing»")
			chart0, chart1, overlap :=
				a.TermAs[Set[A]]("«geometricChart0»"),
				a.TermAs[Set[A]]("«geometricChart1»"),
				a.TermAs[Set[A]]("«geometricOverlap»")
			levelConstants := a.TermAs[Set[A]]("«levelConstants»(r)")
			levelChart0, levelChart1, levelOverlap :=
				a.TermAs[Set[A]]("«levelChart0»(r)"),
				a.TermAs[Set[A]]("«levelChart1»(r)"),
				a.TermAs[Set[A]]("«levelOverlap»(r)")
			power := a.TermAs[symmetric_group.Permutation[A]]("«frobeniusPower»(r)")
			powerMap := a.TermAs[Fun[A, A]]("permutation_map(«frobeniusPower»(r))")
			level := GroupPremises(positive, Read(levelGeometricCurve, x).At(r))
			data := readGeometricCurve(a, x)
			levelX := levelCurve(a, x, positive)
			N, pair := a.ObtainAs[Prod[Set[A], Set[A]]](
				"C is the class of an invertible pair N of the geometric curve of degree zero",
				"∃N:prod(set(A), set(A)). "+
					"    «geometricInvertible»(N) ∧ «geometricDegree»(N) = &0 ∧ C = «geometricClass»(N)",
				By(
					inGeometric,
					data.field,
					data.ring,
					data.line,
					curve_degree.CurvePicZeroGroupDef,
					group.GroupCarrierDef,
					curve_degree.InPicZero.At(
						geometricOps,
						a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
						chart0,
						chart1,
						overlap,
						t,
						C)))
			sigma := a.Conjuncts(
				GroupPremises(Read(powerAutomorphism, x).At(r)),
				"σʳ is an automorphism of the geometric field over K",
				"a ring automorphism of it",
				"permuting its nonzero members")
			automorphic, isomorphism, permutesUnits := sigma[0], sigma[1], sigma[2]
			inField := a.Have(
				"N lies in the geometric field",
				"fst(N) ⊆ «geometricField» ∧ snd(N) ⊆ «geometricField»",
				By(
					pair,
					data.field,
					data.ring,
					data.operations,
					invertible_lattice_pair.InvertibleChartsInField.At(geometricOps, chart0, chart1, overlap, N)))
			sameClass := a.Have(
				"σʳ carries the class of N to that of σʳ(N), so the two classes agree",
				"«geometricClass»(lattice_pair_image(permutation_map(«frobeniusPower»(r)), N)) = "+
					"«geometricClass»(N)",
				By(
					fixed,
					pair,
					automorphic,
					isomorphism,
					inField,
					ring_homomorphism.RingIsomorphismDef.At(geometricRing, geometricRing, powerMap),
					permutesUnits,
					data.field,
					data.ring,
					data.operations,
					curve_degree.PairClassImage.At(geometricOps, powerMap, N)))
			ringParts := a.Have(
				"the ring of the geometric field has its carrier, zero and product from M",
				"«geometricRing».carrier = «geometricField» ∧ "+
					"«geometricRing».zero = X.ambient.zero ∧ "+
					"«geometricRing».mul = X.ambient.mul",
				By(module_record.RestrictRingDef.At(a.TermAs[RingOps[A]]("field_ring(X.ambient)"), geometric)))
			inM := a.Have(
				"N lies in M",
				"fst(N) ⊆ X.ambient.carrier ∧ snd(N) ⊆ X.ambient.carrier",
				BySets(inField, data.subfield, field.SubfieldSubset.At(ops, geometric)))
			ownClass := a.Have(
				"N lies in its own class, as 1 · N",
				"N ∈ «geometricClass»(N)",
				By(
					inM,
					ringParts,
					automorphic,
					isomorphism,
					inField,
					data.subfield,
					field.SubfieldOne.At(ops, geometric),
					field.OneNotZeroOn.Read(M),
					invertible_lattice_pair.ScaleOne.Read(M).At(N),
					curve_degree.InPairClass.At(geometricRing, N, N)))
			scalar, moved := a.ObtainAs[A](
				"so N lies in the class of σʳ(N): it is a multiple a · σʳ(N), a a unit of the geometric field",
				"∃a:A. "+
					"    a ∈ «geometricField» ∧ "+
					"    a ≠ X.ambient.zero ∧ "+
					"    N = "+
					"    lattice_pair_scale(X.ambient.mul, "+
					"        a, "+
					"        lattice_pair_image(permutation_map(«frobeniusPower»(r)), N))",
				By(
					ownClass,
					sameClass,
					ringParts,
					curve_degree.InPairClass.At(
						geometricRing,
						a.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_image(permutation_map(«frobeniusPower»(r)), N)"),
						N)))
			b, coboundary := a.ObtainAs[A](
				"Hilbert's Theorem 90 at the level r writes a as σʳ(b)/b",
				"∃b:A. b ∈ «geometricField» ∧ b ≠ X.ambient.zero ∧ permutation_map(«frobeniusPower»(r), b) = a * b",
				By(M, closed, level, pair, moved, GeometricHilbert90.Read(levelX).At(scalar, N)))
			scaled := a.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_scale(X.ambient.mul, b, N)")
			members := a.Have(
				"a and b lie in M",
				"a ∈ X.ambient.carrier ∧ b ∈ X.ambient.carrier",
				BySets(moved, coboundary, data.subfield, field.SubfieldSubset.At(ops, geometric)))
			imageScaled := a.Have(
				"σʳ(b · N) is σʳ(b) · σʳ(N) = (a · b) · σʳ(N)",
				"lattice_pair_image(permutation_map(«frobeniusPower»(r)), "+
					"    lattice_pair_scale(X.ambient.mul, b, N)) = "+
					"lattice_pair_scale(X.ambient.mul, "+
					"    a * b, "+
					"    lattice_pair_image(permutation_map(«frobeniusPower»(r)), N))",
				By(
					coboundary,
					automorphic,
					isomorphism,
					inField,
					ring_homomorphism.RingIsomorphismDef.At(geometricRing, geometricRing, powerMap),
					permutesUnits,
					data.field,
					data.ring,
					data.operations,
					invertible_lattice_pair.LatticePairImageScale.At(geometricOps, powerMap, b, N)))
			imageInM := a.Have(
				"σʳ(N) lies in X.ambient",
				"fst(lattice_pair_image(permutation_map(«frobeniusPower»(r)), N)) ⊆ X.ambient.carrier ∧ "+
					"snd(lattice_pair_image(permutation_map(«frobeniusPower»(r)), N)) ⊆ X.ambient.carrier",
				BySets(
					automorphic,
					isomorphism,
					inField,
					data.subfield,
					invertible_lattice_pair.LatticePairImageComponents.At(powerMap, N),
					field_automorphism.AutomorphismMapsInto.Inst[A]().At(ops, K, geometric, power),
					field.SubfieldSubset.At(ops, geometric)))
			commutes := a.Have(
				"a · b is b · a",
				"a * b = b * a",
				ByArith(M, members))
			stable := a.Have(
				"so σʳ fixes b · N = b · (a · σʳ(N))",
				"lattice_pair_image(permutation_map(«frobeniusPower»(r)), "+
					"    lattice_pair_scale(X.ambient.mul, b, N)) = "+
					"lattice_pair_scale(X.ambient.mul, b, N)",
				By(
					M,
					imageScaled,
					imageInM,
					commutes,
					moved,
					members,
					invertible_lattice_pair.ScaleScale.At(
						ops,
						scalar,
						b,
						a.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_image(permutation_map(«frobeniusPower»(r)), N)"))))
			invertibleScaled := a.Have(
				"b · N is an invertible pair of the geometric curve, b being a unit",
				"«geometricInvertible»(lattice_pair_scale(X.ambient.mul, b, N))",
				By(
					coboundary,
					inField,
					pair,
					data.field,
					data.ring,
					data.operations,
					data.overlapInField,
					data.biaffine,
					invertible_lattice_pair.InvertibleLatticeScale.At(geometricOps, chart0, chart1, overlap, t, b, N)))
			_, traces := a.LetAs[Prod[Set[A], Set[A]]](
				"B",
				"(fst(lattice_pair_scale(X.ambient.mul, b, N)) ∩ «levelField»(r), "+
					"    snd(lattice_pair_scale(X.ambient.mul, b, N)) ∩ «levelField»(r))")
			descended := a.Have(
				"b · N is the extension of B, the pair of its traces "+
					"on the level field, an invertible pair of the level",
				"«levelInvertible»(r, B) ∧ «toGeometricPair»(B) = lattice_pair_scale(X.ambient.mul, b, N)",
				By(
					M,
					closed,
					level,
					stable,
					invertibleScaled,
					traces,
					FrobeniusFixedPairDescends.Read(levelX).At(scaled)))
			levelPair := a.Have(
				"B extends to b · N, with the same degree, and its class to the class of b · N",
				"«geometricDegree»(lattice_pair_scale(X.ambient.mul, b, N)) = «levelDegree»(r, B) ∧ "+
					"«toGeometricClass»(«levelClass»(r, B)) = "+
					"«geometricClass»(lattice_pair_scale(X.ambient.mul, b, N))",
				By(closed, fieldK, smooth, positive, descended, PicZeroExtensionInjective.Read(x).At(r)))
			scaledLike := a.Have(
				"b · N has the degree and the class of N",
				"«geometricDegree»(lattice_pair_scale(X.ambient.mul, b, N)) = «geometricDegree»(N) ∧ "+
					"«geometricClass»(lattice_pair_scale(X.ambient.mul, b, N)) = «geometricClass»(N)",
				By(
					pair,
					invertibleScaled,
					coboundary,
					data.field,
					data.ring,
					data.line,
					data.operations,
					data.overlapInField,
					data.biaffine,
					curve_degree.DegreeScale.At(
						geometricOps,
						a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
						chart0,
						chart1,
						overlap,
						t,
						b,
						N),
					curve_degree.PairClassEqIff.At(geometricOps, chart0, chart1, overlap, t, N, scaled)))
			extended := a.Have(
				"so the class of B is of degree zero and extends to the class of N",
				"«levelClass»(r, B) ∈ «levelPicZero»(r).carrier ∧ "+
					"«toGeometricClass»(«levelClass»(r, B)) = «geometricClass»(N)",
				By(
					level,
					pair,
					descended,
					levelPair,
					scaledLike,
					curve_degree.CurvePicZeroGroupDef,
					group.GroupCarrierDef,
					curve_degree.InPicZero.At(
						a.TermAs[FieldOps[A]]("restrict_field(X.ambient, «levelField»(r))"),
						levelConstants,
						levelChart0,
						levelChart1,
						levelOverlap,
						t,
						a.TermAs[Set[Prod[Set[A], Set[A]]]]("«levelClass»(r, B)"))))
			a.Show(
				"C is the extension of the class of B",
				BySets(pair, extended))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			x Fact,
			r *Expr[Nat],
			positive Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M := curveX.Ambient
			closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
			a.Do(Simp(Fwd(set_basic.Extension)))
			C := a.FixAs[Set[Prod[Set[A], Set[A]]]]("C")
			a.Iff()
			a.Forward(
				"the extension of a class of the level is a class σʳ fixes",
				func(b *Argument, extended Fact) {
					Y, from := b.ObtainAs[Set[Prod[Set[A], Set[A]]]](
						"C extends a class Y of degree zero of the level",
						"∃Y:set(prod(set(A), set(A))). Y ∈ «levelPicZero»(r).carrier ∧ C = «toGeometricClass»(Y)",
						BySets(extended))
					b.Show(
						"which σʳ fixes",
						By(positive, from, At(Read(levelClassesFixed, x), r, Y)))
				})
			a.Backward(
				"a class σʳ fixes extends a class of the level",
				func(b *Argument, fixed Fact) {
					b.Show(
						"by Hilbert's Theorem 90 and the descent of a fixed pair",
						BySets(M, closed, fieldK, smooth, positive, fixed, At(Read(fixedClassesDescend, x), r, C)))
				})
		})
	}),
})}
