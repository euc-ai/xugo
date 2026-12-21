package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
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
		"∀x v d:(num → real). "+
			"    dot⟨2⟩(real_add, real_mul, λk:num. x(k) + v(k), d) = "+
			"    dot⟨2⟩(real_add, real_mul, x, d) + dot⟨2⟩(real_add, real_mul, v, d)",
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
		Conclusion: "plane_support({λk:num. u(k) + v(k) | u | u ∈ S}, d) = " +
			"plane_support(S, d) + dot⟨2⟩(real_add, real_mul, v, d)",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], v, d *Arrow[Nat, Real], h Fact) {
		data := a.Conjuncts(
			h,
			"the set is finite",
			"the set is inhabited")
		shift := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λu:(num → real). λk:num. u(k) + v(k)")
		translate := a.TermAs[Set[Fun[Nat, Real]]]("{λk:num. u(k) + v(k) | u | u ∈ S}")
		raised := a.TermAs[Real]("plane_support(S, d) + dot⟨2⟩(real_add, real_mul, v, d)")
		asImage := set_image.SimpleImage.At(shift, S)
		translateData := TranslateFiniteNonempty.At(S, v)
		pointwise := a.Have(
			"a point of S lies below its support, and translating adds the same amount to both sides",
			Statement{
				Binders:    "∀x:(num → real).",
				Hypotheses: []string{"x ∈ S"},
				Conclusion: "dot⟨2⟩(real_add, real_mul, λk:num. x(k) + v(k), d) ≤ " +
					"plane_support(S, d) + dot⟨2⟩(real_add, real_mul, v, d)",
			},
			ByArith(data[0], PlaneDotTranslate, finite_polyhedra.PointBelowSupport))
		belowRaised := a.Have(
			"so every point of the translated set lies below the raised support",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ {λk:num. u(k) + v(k) | u | u ∈ S}"},
				Conclusion: "dot⟨2⟩(real_add, real_mul, y, d) ≤ " +
					"plane_support(S, d) + dot⟨2⟩(real_add, real_mul, v, d)",
			},
			By(
				pointwise,
				asImage,
				set_image.ForallInImage.At(shift, S, a.TermAs[Set[Fun[Nat, Real]]](
					"λy:(num → real). "+
						"    dot⟨2⟩(real_add, real_mul, y, d) ≤ plane_support(S, d) + dot⟨2⟩(real_add, real_mul, v, d)"))))
		upper := a.Have(
			"so the raised support bounds the support of the translated set",
			"plane_support({λk:num. u(k) + v(k) | u | u ∈ S}, d) ≤ "+
				"plane_support(S, d) + dot⟨2⟩(real_add, real_mul, v, d)",
			By(belowRaised, h, translateData, finite_polyhedra.SupportLeastBound.At(translate, d, raised)))
		x, attained := a.ObtainAs[Fun[Nat, Real]](
			"a point x of S attains the support of S in the direction d",
			"∃x:(num → real). x ∈ S ∧ plane_support(S, d) = dot⟨2⟩(real_add, real_mul, x, d)",
			By(data[0], data[1], finite_polyhedra.SupportAttained.At(S, d)))
		reached := a.Have(
			"the translate of x lies below the support of the translated set",
			"dot⟨2⟩(real_add, real_mul, λk:num. x(k) + v(k), d) ≤ "+
				"plane_support({λk:num. u(k) + v(k) | u | u ∈ S}, d)",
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
				"vec_sub(real_sub, λk:num. x(k) + w(k), λk:num. y(k) + w(k)) = vec_sub(real_sub, x, y)",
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
				"    plane_support(S, polar_direction(t)) + dot⟨2⟩(real_add, real_mul, v, polar_direction(t))",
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
