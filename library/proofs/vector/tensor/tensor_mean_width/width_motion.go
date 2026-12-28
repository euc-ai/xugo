// width_motion.go — the width under translation and scaling. Translating a
// finite nonempty set by v raises its support in every direction d by the
// dot product of v with d and keeps the distance of every two points, so it
// keeps the width; scaling the set about the origin by r ≥ 0 multiplies its
// support in every direction, the distances and the width by r. In each case
// the fan of the set, moved the same way, is a cyclic normal fan of the moved
// set, and PlaneWidth reads the width off its edges. Only the first two
// coordinates enter the support and the width, so neither the set nor the
// translation need lie in the plane.

package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaneDotTranslate — the dot product in the plane is additive in its first argument: translating
// x by v adds the dot product of v with d. Both sides are read in the first two coordinates.
var PlaneDotTranslate = planeDotTranslateThm{family.Add(registry.ProofEntry{
	Name: "PlaneDotTranslate",
	Key:  "prop_5e6a96aac4082ee9",
	Build: family.Theorem(
		"∀x v d:(num → real). ⟪λk:num. x(k) + v(k), d⟫_2 = ⟪x, d⟫_2 + ⟪v, d⟫_2",
		func(a *Argument, x, v, d *Arrow[Nat, Real]) {
			a.Show(
				"each dot product is the sum of its two coordinate products",
				ByArith(finite_polyhedra.PlaneDotCoordinates))
		}),
})}

// TranslateFiniteNonempty — the translate of a finite nonempty set of points by v is finite and
// nonempty: it is the image of the set under the translation.
var TranslateFiniteNonempty = translateFiniteNonemptyThm{family.Add(registry.ProofEntry{
	Name: "TranslateFiniteNonempty",
	Key:  "prop_da5d430493832217",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀v:(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "finite({λk:num. u(k) + v(k) | u | u ∈ S}) ∧ {λk:num. u(k) + v(k) | u | u ∈ S} ≠ ∅",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], v *Arrow[Nat, Real], h Fact) {
		shift := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λu:(num → real). λk:num. u(k) + v(k)")
		a.Show(
			"the image of a finite nonempty set is finite and nonempty",
			By(
				h,
				set_image.SimpleImage.At(shift, S),
				finite_set.FiniteImage.At(shift, S),
				set_image.ImageEqEmpty.At(shift, S)))
	}),
})}

// PlaneSupportTranslate — translating a finite nonempty set by v raises its support in every
// direction d by the dot product of v with d. A point of the set attains the support, and its
// translate bounds the support of the translated set from below; every translated point lies
// below the raised support, which bounds it from above.
var PlaneSupportTranslate = planeSupportTranslateThm{family.Add(registry.ProofEntry{
	Name: "PlaneSupportTranslate",
	Key:  "prop_a120af58b1e8ddef",
	Reading: "Only the first two coordinates enter the support, " +
		"so neither the set nor the translation need lie in the plane.",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀v d:(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "plane_support({λk:num. u(k) + v(k) | u | u ∈ S}, d) = plane_support(S, d) + ⟪v, d⟫_2",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], v, d *Arrow[Nat, Real], h Fact) {
		data := a.Conjuncts(
			h,
			"the set is finite",
			"the set is inhabited")
		shift := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λu:(num → real). λk:num. u(k) + v(k)")
		translate := a.TermAs[Set[Fun[Nat, Real]]]("{λk:num. u(k) + v(k) | u | u ∈ S}")
		raised := a.TermAs[Real]("plane_support(S, d) + ⟪v, d⟫_2")
		asImage := set_image.SimpleImage.At(shift, S)
		translateData := TranslateFiniteNonempty.At(S, v)
		pointwise := a.Have(
			"a point of S lies below its support, and translating adds the same amount to both sides",
			"∀x:(num → real). x ∈ S ⇒ ⟪λk:num. x(k) + v(k), d⟫_2 ≤ plane_support(S, d) + ⟪v, d⟫_2",
			ByArith(data[0], PlaneDotTranslate, finite_polyhedra.PointBelowSupport))
		belowRaised := a.Have(
			"so every point of the translated set lies below the raised support",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ {λk:num. u(k) + v(k) | u | u ∈ S}"},
				Conclusion: "⟪y, d⟫_2 ≤ plane_support(S, d) + ⟪v, d⟫_2",
			},
			By(
				pointwise,
				asImage,
				set_image.ForallInImage.At(shift, S, a.TermAs[Set[Fun[Nat, Real]]](
					"λy:(num → real). ⟪y, d⟫_2 ≤ plane_support(S, d) + ⟪v, d⟫_2"))))
		upper := a.Have(
			"so the raised support bounds the support of the translated set",
			"plane_support({λk:num. u(k) + v(k) | u | u ∈ S}, d) ≤ plane_support(S, d) + ⟪v, d⟫_2",
			By(belowRaised, h, translateData, finite_polyhedra.SupportLeastBound.At(translate, d, raised)))
		x, attained := a.ObtainAs[Fun[Nat, Real]](
			"a point x of S attains the support of S in the direction d",
			"∃x:(num → real). x ∈ S ∧ plane_support(S, d) = ⟪x, d⟫_2",
			By(data[0], data[1], finite_polyhedra.SupportAttained.At(S, d)))
		reached := a.Have(
			"the translate of x lies below the support of the translated set",
			"⟪λk:num. x(k) + v(k), d⟫_2 ≤ plane_support({λk:num. u(k) + v(k) | u | u ∈ S}, d)",
			By(
				h,
				translateData,
				attained,
				asImage,
				finite_polyhedra.PointBelowSupport.At(
					translate, a.TermAs[Fun[Nat, Real]]("λk:num. x(k) + v(k)"), d),
				set_image.FunInImage.At(shift, S, x)))
		a.Show(
			"the two bounds meet",
			ByArith(PlaneDotTranslate.At(x, v, d), upper, reached, attained))
	}),
})}

// DistTranslate — translating two points by the same vector keeps their distance: the translation
// cancels in their difference.
var DistTranslate = distTranslateThm{family.Add(registry.ProofEntry{
	Name: "DistTranslate",
	Key:  "prop_39a5487c75005e57",
	Build: family.Theorem(
		"∀n:num. ∀x y w:(num → real). dist⟨n⟩(λk:num. x(k) + w(k), λk:num. y(k) + w(k)) = dist⟨n⟩(x, y)",
		func(a *Argument, n *Expr[Nat], x, y, w *Arrow[Nat, Real]) {
			difference := a.Have(
				"the translation cancels in the difference",
				"(λk:num. x(k) + w(k)) - (λk:num. y(k) + w(k)) = x - y",
				Funext(),
				Simp(Fwd(vec_space.VecSubDef)),
				ByArith())
			a.Show(
				"the distance is the norm of the difference",
				Simp(Fwd(euclidean.VecDistDef), Fwd(difference)),
				Basic())
		}),
})}

// PlaneWidthTranslate — the width of a finite nonempty set does not change under translation.
// Translating the cyclic normal fan of the set by v gives a cyclic normal fan of the translated
// set, since translation raises the support in each direction by the dot product with v; the
// two fans have the same edge lengths, so PlaneWidth gives the same width to both sets.
var PlaneWidthTranslate = planeWidthTranslateThm{family.Add(registry.ProofEntry{
	Name: "PlaneWidthTranslate",
	Key:  "prop_e7da2db7e6256f51",
	Reading: "Only the first two coordinates enter the width, so " +
		"neither the set nor the translation need lie in the plane.",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀v:(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "plane_width({λk:num. u(k) + v(k) | u | u ∈ S}) = plane_width(S)",
	}, func(arg *Argument, S *Expr[Set[Fun[Nat, Real]]], v *Arrow[Nat, Real], h Fact) {
		data := arg.Conjuncts(
			h,
			"the set is finite",
			"the set is inhabited")
		shift := arg.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λu:(num → real). λk:num. u(k) + v(k)")
		translate := arg.TermAs[Set[Fun[Nat, Real]]]("{λk:num. u(k) + v(k) | u | u ∈ S}")
		asImage := set_image.SimpleImage.At(shift, S)
		n, a, p, fan := arg.Obtain3As[Nat, Fun[Nat, Real], Fun[Nat, Fun[Nat, Real]]](
			"take a cyclic normal fan of S",
			"∃n:num. ∃a:(num → real). ∃p:(num → num → real). polygon_fan(S, n, a, p)",
			By(h, ConvexPolygonPerimeter.At(S)))
		width := arg.Have(
			"twice the width of S is the perimeter of its fan",
			"&2 * plane_width(S) = Σ_{i<n} dist⟨2⟩(p(i), p(i + 1))",
			By(h, fan, PlaneWidth.At(S, n, a, p)))
		fanData := arg.Conjuncts(
			arg.Unfolded(fan, PolygonFanDef),
			"the fan has an arc",
			"the angles close one turn",
			"the polygon closes",
			"each arc has its supporting vertex")
		raised := arg.Have(
			"translation raises the support in each direction by the dot product with v",
			"∀t:real. "+
				"    plane_support({λk:num. u(k) + v(k) | u | u ∈ S}, polar_direction(t)) = "+
				"    plane_support(S, polar_direction(t)) + ⟪v, polar_direction(t)⟫_2",
			By(data[0], data[1], PlaneSupportTranslate))
		shiftedFan := arg.Have(
			"translating the vertices by v gives a cyclic normal fan of the translated set",
			"polygon_fan({λk:num. u(k) + v(k) | u | u ∈ S}, n, a, λi:num. λk:num. p(i, k) + v(k))",
			Unfold(PolygonFanDef),
			SplitConj(
				Case(
					"the arcs, the turn and the closing vertex are those of the fan of S",
					By(Normalized, fanData[0], fanData[1], fanData[2])),
				Case(
					"each translated vertex lies in the translated set and supports it on its arc",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						index := b.Assume()
						vertex := b.TermAs[Fun[Nat, Real]]("p(i)")
						b.Show(
							"the vertex supports S there, and the support and its projection rise by the same amount",
							By(
								index,
								fanData[3].At(i),
								raised,
								asImage,
								set_image.FunInImage.At(shift, S, vertex),
								At(PlaneDotTranslate, vertex, v)))
					}))))
		shiftedWidth := arg.Have(
			"twice the width of the translated set is the perimeter of the translated fan",
			"&2 * plane_width({λk:num. u(k) + v(k) | u | u ∈ S}) = "+
				"Σ_{i<n} dist⟨2⟩(λk:num. p(i, k) + v(k), λk:num. p(i + 1, k) + v(k))",
			By(
				h,
				TranslateFiniteNonempty.At(S, v),
				shiftedFan,
				PlaneWidth.At(
					translate, n, a, arg.TermAs[Fun[Nat, Fun[Nat, Real]]]("λi:num. λk:num. p(i, k) + v(k)"))))
		sameEdges := arg.Simplified(shiftedWidth, Fwd(DistTranslate))
		arg.Show(
			"the translated fan has the same edge lengths",
			ByArith(width, sameEdges))
	}),
})}

// PlaneDotScale — the dot product in the plane is homogeneous in its first argument: scaling x by
// r scales the dot product with d by r. Both sides are read in the first two coordinates.
var PlaneDotScale = planeDotScaleThm{family.Add(registry.ProofEntry{
	Name: "PlaneDotScale",
	Key:  "prop_246cf7d6a0813220",
	Build: family.Theorem(
		"∀r:real. ∀x d:(num → real). ⟪λk:num. r * x(k), d⟫_2 = r * ⟪x, d⟫_2",
		func(a *Argument, r *Expr[Real], x, d *Arrow[Nat, Real]) {
			a.Show(
				"each dot product is the sum of its two coordinate products",
				ByArith(finite_polyhedra.PlaneDotCoordinates))
		}),
})}

// PlaneSupportScale — scaling a finite nonempty set by r ≥ 0 scales its support in every
// direction d by r. Every scaled point lies below r times the support, which bounds the support
// of the scaled set from above; a point of the set attains the support, and its scaled copy
// bounds the support of the scaled set from below.
var PlaneSupportScale = planeSupportScaleThm{family.Add(registry.ProofEntry{
	Name: "PlaneSupportScale",
	Key:  "prop_30fca20971d89fc7",
	Reading: "Only the first two coordinates enter the support, so the set need " +
		"not lie in the plane. At r = 0 the scaled set is the origin, of support zero.",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀r:real. ∀d:(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"&0 ≤ r",
		},
		Conclusion: "plane_support({λk:num. r * u(k) | u | u ∈ S}, d) = r * plane_support(S, d)",
	}, func(
		a *Argument,
		S *Expr[Set[Fun[Nat, Real]]],
		r *Expr[Real],
		d *Arrow[Nat, Real],
		finite, nonempty, nonneg Fact,
	) {
		scale := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λu:(num → real). λk:num. r * u(k)")
		scaled := a.TermAs[Set[Fun[Nat, Real]]]("{λk:num. r * u(k) | u | u ∈ S}")
		bound := a.TermAs[Real]("r * plane_support(S, d)")
		asImage := set_image.SimpleImage.At(scale, S)
		pointwise := a.Have(
			"a point of S lies below its support, and scaling by r ≥ 0 multiplies both sides by r",
			"∀x:(num → real). x ∈ S ⇒ ⟪λk:num. r * x(k), d⟫_2 ≤ r * plane_support(S, d)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				member := b.Assume()
				b.Show(
					"r times the dot product of x is at most r times the support",
					By(
						finite,
						nonneg,
						member,
						PlaneDotScale.At(r, x, d),
						finite_polyhedra.PointBelowSupport.At(S, x, d),
						real_order_ring.LessEqMulLeft.At(
							r,
							b.TermAs[Real]("⟪x, d⟫_2"),
							b.TermAs[Real]("plane_support(S, d)"))))
			}))
		belowScaled := a.Have(
			"so every point of the scaled set lies below r times the support",
			"∀y:(num → real). y ∈ {λk:num. r * u(k) | u | u ∈ S} ⇒ ⟪y, d⟫_2 ≤ r * plane_support(S, d)",
			By(
				pointwise,
				asImage,
				set_image.ForallInImage.At(scale, S, a.TermAs[Set[Fun[Nat, Real]]](
					"λy:(num → real). ⟪y, d⟫_2 ≤ r * plane_support(S, d)"))))
		upper := a.Have(
			"so r times the support bounds the support of the scaled set",
			"plane_support({λk:num. r * u(k) | u | u ∈ S}, d) ≤ r * plane_support(S, d)",
			By(
				belowScaled,
				nonempty,
				asImage,
				set_image.ImageEqEmpty.At(scale, S),
				finite_polyhedra.SupportLeastBound.At(scaled, d, bound)))
		x, attained := a.ObtainAs[Fun[Nat, Real]](
			"a point x of S attains the support of S in the direction d",
			"∃x:(num → real). x ∈ S ∧ plane_support(S, d) = ⟪x, d⟫_2",
			By(finite, nonempty, finite_polyhedra.SupportAttained.At(S, d)))
		reached := a.Have(
			"the scaled copy of x lies below the support of the scaled set",
			"⟪λk:num. r * x(k), d⟫_2 ≤ plane_support({λk:num. r * u(k) | u | u ∈ S}, d)",
			By(
				finite,
				attained,
				asImage,
				finite_set.FiniteImage.At(scale, S),
				set_image.FunInImage.At(scale, S, x),
				finite_polyhedra.PointBelowSupport.At(scaled, a.TermAs[Fun[Nat, Real]]("λk:num. r * x(k)"), d)))
		a.Show(
			"the two bounds meet",
			ByArith(PlaneDotScale.At(r, x, d), upper, reached, attained))
	}),
})}

// DistScale — scaling two points by r ≥ 0 scales their distance by r, in any
// dimension: the difference of the scaled points is r times their
// difference, whose norm is |r| times the norm.
var DistScale = distScaleThm{family.Add(registry.ProofEntry{
	Name: "DistScale",
	Key:  "prop_1e059107d741277f",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀r:real. ∀x y:(num → real).",
		Hypotheses: []string{"&0 ≤ r"},
		Conclusion: "dist⟨n⟩(λk:num. r * x(k), λk:num. r * y(k)) = r * dist⟨n⟩(x, y)",
	}, func(a *Argument, n *Expr[Nat], r *Expr[Real], x, y *Vec[Real, DimN], nonneg Fact) {
		difference := a.Have(
			"the difference of the scaled points is r times their difference",
			"(λk:num. r * x(k)) - (λk:num. r * y(k)) = r • (x - y)",
			Funext(),
			Simp(Fwd(vec_space.VecSubDef), Fwd(vec_space.VecScalarMulDef)),
			ByArith())
		a.Show(
			"the distance is the norm of the difference, and |r| = r",
			By(
				nonneg,
				difference,
				euclidean.VecDistDef,
				euclidean.NormSmul.At(r, a.VecAs[Real, DimN]("x - y")),
				real_sgn_abs.AbsFixedIffNonneg.At(r)))
	}),
})}

// PlaneWidthScale — scaling a finite nonempty set by r ≥ 0 scales its width by r. Scaling the
// cyclic normal fan of the set by r gives a cyclic normal fan of the scaled set, since scaling
// multiplies the support in each direction by r; the edges of the scaled fan are r times the
// edges of the fan, so PlaneWidth gives the scaled set r times the width.
var PlaneWidthScale = planeWidthScaleThm{family.Add(registry.ProofEntry{
	Name: "PlaneWidthScale",
	Key:  "prop_d4694d58a0967f0d",
	Reading: "Only the first two coordinates enter the width, so the " +
		"set need not lie in the plane. The width is the half perimeter " +
		"of the convex hull, which scaling about the origin stretches by r.",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀r:real.",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"&0 ≤ r",
		},
		Conclusion: "plane_width({λk:num. r * u(k) | u | u ∈ S}) = r * plane_width(S)",
	}, func(arg *Argument, S *Expr[Set[Fun[Nat, Real]]], r *Expr[Real], finite, nonempty, nonneg Fact) {
		scale := arg.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λu:(num → real). λk:num. r * u(k)")
		scaled := arg.TermAs[Set[Fun[Nat, Real]]]("{λk:num. r * u(k) | u | u ∈ S}")
		asImage := set_image.SimpleImage.At(scale, S)
		n, a, p, fan := arg.Obtain3As[Nat, Fun[Nat, Real], Fun[Nat, Fun[Nat, Real]]](
			"take a cyclic normal fan of S",
			"∃n:num. ∃a:(num → real). ∃p:(num → num → real). polygon_fan(S, n, a, p)",
			By(finite, nonempty, ConvexPolygonPerimeter.At(S)))
		width := arg.Have(
			"twice the width of S is the perimeter of its fan",
			"&2 * plane_width(S) = Σ_{i<n} dist⟨2⟩(p(i), p(i + 1))",
			By(finite, nonempty, fan, PlaneWidth.At(S, n, a, p)))
		fanData := arg.Conjuncts(
			arg.Unfolded(fan, PolygonFanDef),
			"the fan has an arc",
			"the angles close one turn",
			"the polygon closes",
			"each arc has its supporting vertex")
		multiplied := arg.Have(
			"scaling multiplies the support in each direction by r",
			"∀t:real. "+
				"    plane_support({λk:num. r * u(k) | u | u ∈ S}, polar_direction(t)) = "+
				"    r * plane_support(S, polar_direction(t))",
			By(finite, nonempty, nonneg, PlaneSupportScale))
		scaledFan := arg.Have(
			"scaling the vertices by r gives a cyclic normal fan of the scaled set",
			"polygon_fan({λk:num. r * u(k) | u | u ∈ S}, n, a, λi:num. λk:num. r * p(i, k))",
			Unfold(PolygonFanDef),
			SplitConj(
				Case(
					"the arcs, the turn and the closing vertex are those of the fan of S",
					By(Normalized, fanData[0], fanData[1], fanData[2])),
				Case(
					"each scaled vertex lies in the scaled set and supports it on its arc",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						index := b.Assume()
						vertex := b.TermAs[Fun[Nat, Real]]("p(i)")
						b.Show(
							"the vertex supports S there, and the support and its projection scale by r alike",
							By(
								index,
								fanData[3].At(i),
								multiplied,
								asImage,
								set_image.FunInImage.At(scale, S, vertex),
								At(PlaneDotScale, r, vertex)))
					}))))
		scaledWidth := arg.Have(
			"twice the width of the scaled set is the perimeter of the scaled fan",
			"&2 * plane_width({λk:num. r * u(k) | u | u ∈ S}) = "+
				"Σ_{i<n} dist⟨2⟩(λk:num. r * p(i, k), λk:num. r * p(i + 1, k))",
			By(
				finite,
				nonempty,
				asImage,
				finite_set.FiniteImage.At(scale, S),
				set_image.ImageEqEmpty.At(scale, S),
				scaledFan,
				PlaneWidth.At(scaled, n, a, arg.TermAs[Fun[Nat, Fun[Nat, Real]]]("λi:num. λk:num. r * p(i, k)"))))
		edges := arg.Have(
			"each edge of the scaled fan is r times the edge of the fan",
			"Σ_{i<n} dist⟨2⟩(λk:num. r * p(i, k), λk:num. r * p(i + 1, k)) = "+
				"r * Σ_{i<n} dist⟨2⟩(p(i), p(i + 1))",
			By(nonneg, DistScale, real_sum.ScalarLeft, real_sum.CongruenceEverywhere))
		arg.Show(
			"so the perimeter, and the width, scale by r",
			ByArith(width, scaledWidth, edges))
	}),
})}
