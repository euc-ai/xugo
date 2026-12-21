// motion.go — the value of a tensor functional at a fixed nonzero tensor as
// its legs move: it is jointly convex in the sites of the legs; the soft
// bound on a nonzero integral tensor keeps the value bounded above when every
// leg is translated by one vector; and a convex function on the line bounded
// above is constant, so the value does not change when all legs are
// translated together.

package cone_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// TensorFunctionalConvexity — the value of a tensor functional at a fixed nonzero tensor is
// jointly convex in the sites of its legs: a nonzero c makes c·T integral and shifts every value
// by ν(c); over the integral elements the functional is a spectral price whose distance is the
// Euclidean one times log 2, so the mixed site of each leg lies the fraction a of the way along
// a geodesic from x(i) to y(i), and placement_convexity.CommonFractionConvexity bounds the value
// of c·T there; the shift by ν(c) cancels, the weights adding to one.
var TensorFunctionalConvexity = tensorFunctionalConvexityThm{family.Add(registry.ProofEntry{
	Name: "TensorFunctionalConvexity",
	Key:  "prop_e968943e5717e2ea",
	Reading: "The legs of T sit at points x(i) and y(i) of the plane, and the mixed " +
		"placement moves every leg the same fraction a of the way from x(i) to y(i).",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x y:(num → num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, T)",
			"site_nonzero(field_ring(K), T)",
			"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane ∧ y(i) ∈ vec_plane",
			"&0 ≤ a",
			"a ≤ &1",
		},
		Conclusion: "p(site_group(field_ring(K), T, «mix»)) ≤ " +
			"(&1 - a) * p(site_group(field_ring(K), T, x)) + a * p(site_group(field_ring(K), T, y))",
		Abbrev: Abbrev{
			{Name: "mix", Text: "λi:num. λk:num. (&1 - a) * x(i, k) + a * y(i, k)"},
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		x, y *Arrow[Nat, Fun[Nat, Real]],
		a *Expr[Real],
		functional, onT, nonzero, legs, aNonneg, aAtMostOne Fact,
	) {
		_, scaling := arg.ObtainAs[A](
			"a nonzero c of K that makes T integral and shifts "+
				"its value by ν(c) at every placement in the plane",
			"∃c:A. "+
				"    c ∈ K.carrier ∧ "+
				"    c ≠ K.zero ∧ "+
				"    site_tensor_on(«integers», "+
				"        J, "+
				"        site_tensor_of(T.labels, λl:num → num → num. c * T.coeff(l))) ∧ "+
				"    (∀u:num → num → real. "+
				"        (∀i:num. i ∈ J ⇒ u(i) ∈ vec_plane) ⇒ "+
				"        p(site_group(field_ring(K), "+
				"                site_tensor_of(T.labels, λl:num → num → num. c * T.coeff(l)), "+
				"                u)) = "+
				"        ν(c) + p(site_group(field_ring(K), T, u)))",
			By(functional, onT, nonzero, IntegralScaling))
		U, UDef := arg.LetAs[SiteTensor[A, Nat]](
			"U", "site_tensor_of(T.labels, λl:num → num → num. c * T.coeff(l))")
		given := arg.Conjuncts(
			scaling,
			"c lies in K",
			"c is not zero",
			"U = c·T is a tensor on J over the integral elements",
			"and its value is ν(c) more than T's at every placement in the plane")
		isField := arg.Conjuncts(
			arg.Unfolded(functional, TensorFunctionalDef),
			"K is a field",
			"ν adds on products of nonzero elements and is ultrametric",
			"p is ν on scalars",
			"p adds on products, falls under integral restrictions and is a soft maximum on direct sums")[0]
		ring := field.RingOn.Read(isField)
		integers := arg.TermAs[RingOps[A]]("«integers»")
		plane := arg.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
		mix := arg.TermAs[Fun[Nat, Fun[Nat, Real]]]("«mix»")
		two := arg.TermAs[Nat]("2")
		zero := arg.TermAs[Real]("&0")
		spectral := arg.Conjuncts(
			arg.Have(
				"over the integral elements p is a spectral price on "+
					"the plane, its distance the Euclidean one times log 2",
				"integral_domain_on(«integers») ∧ "+
					"spectral_prices(«integers», vec_plane, p) ∧ "+
					"(∀u v:(num → real). "+
					"    u ∈ vec_plane ∧ v ∈ vec_plane ⇒ "+
					"    price_distance(«integers», p, u, v) = dist⟨2⟩(u, v) * log(&2))",
				By(functional, IntegralSpectralPrices)),
			"the integral elements form an integral domain",
			"p is a spectral price over them",
			"its price distance is the Euclidean distance times log 2")
		w, nonzeroAt := arg.ObtainAs[Fun2[Nat, Nat, Nat]](
			"a choice of labels w where T's coefficient is not zero",
			"∃w:num → num → num. T.coeff(w) ≠ K.zero",
			By(Normalized, nonzero, site_tensor.SiteNonzeroDef, field.FieldRingDef, module_record.RingZeroDef))
		integralNonzero := arg.Have(
			"U is nonzero over the integral elements: at w its "+
				"coefficient is c times T's, a product of nonzero elements",
			"site_nonzero(«integers», U)",
			UDef.Rw(),
			Simp(
				Fwd(site_tensor.SiteNonzeroDef),
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RingZeroDef),
				Fwd(site_tensor.SiteCoeffDef)),
			Witness(w),
			By(
				nonzeroAt,
				given[0],
				given[1],
				onT,
				field.MulEqZeroOn.Read(isField),
				At(site_tensor.OnCoeffIn.Read(ring), J, T, w)))
		mixIn := arg.Have(
			"the mixed sites are points of the plane: past the second "+
				"coordinate both legs vanish, and so does their combination",
			"∀i:num. i ∈ J ⇒ «mix»(i) ∈ vec_plane",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inJ := b.Assume()
				xi := b.TermAs[Fun[Nat, Real]]("x(i)")
				yi := b.TermAs[Fun[Nat, Real]]("y(i)")
				b.Show(
					"read the coordinates of x(i) and y(i) past the second",
					Simp(Fwd(euclidean.VecPlaneDef), Fwd(vec_space.VecDef)),
					ByArith(legs.At(i), inJ, At(vec_space.VecDef, zero, two, xi), At(vec_space.VecDef, zero, two, yi)))
			}))
		distances := arg.Have(
			"each mixed site is a times the distance from x(i) to "+
				"y(i) away from x(i), and 1 − a times it away from y(i)",
			"∀i:num. "+
				"    dist⟨2⟩(x(i), «mix»(i)) = a * dist⟨2⟩(x(i), y(i)) ∧ "+
				"    dist⟨2⟩(«mix»(i), y(i)) = (&1 - a) * dist⟨2⟩(x(i), y(i))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				gap := b.TermAs[Fun[Nat, Real]]("vec_sub(real_sub, x(i), y(i))")
				offsets := b.Have(
					"x(i) less the mixed site is a times x(i) − y(i), and the mixed site less y(i) is 1 − a times it",
					"vec_sub(real_sub, x(i), «mix»(i)) = "+
						"vec_scalar_mul(real_mul, a, vec_sub(real_sub, x(i), y(i))) ∧ "+
						"vec_sub(real_sub, «mix»(i), y(i)) = "+
						"vec_scalar_mul(real_mul, &1 - a, vec_sub(real_sub, x(i), y(i)))",
					SplitConjAll(
						Case(
							"coordinate by coordinate, x(i) less the combination is a times the difference",
							Funext(),
							Simp(Fwd(vec_space.VecSubDef), Fwd(vec_space.VecScalarMulDef)),
							ByArith()),
						Case(
							"and the combination less y(i) is 1 − a times it",
							Funext(),
							Simp(Fwd(vec_space.VecSubDef), Fwd(vec_space.VecScalarMulDef)),
							ByArith())))
				b.Show(
					"the norm takes out the nonnegative factors a and 1 − a",
					Simp(Fwd(euclidean.VecDistDef)),
					ByArith(
						offsets,
						aNonneg,
						aAtMostOne,
						At(euclidean.NormSmul, two, a, gap),
						At(euclidean.NormSmul, two, b.TermAs[Real]("&1 - a"), gap)))
			}))
		geodesics := arg.Have(
			"each mixed site lies in the plane the fraction a of the way from "+
				"x(i) to y(i) for the price distance, the Euclidean one scaled by log 2",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ J"},
				Conclusion: "x(i) ∈ vec_plane ∧ " +
					"y(i) ∈ vec_plane ∧ " +
					"«mix»(i) ∈ vec_plane ∧ " +
					"price_distance(«integers», p, x(i), «mix»(i)) = a * price_distance(«integers», p, x(i), y(i)) ∧ " +
					"price_distance(«integers», p, «mix»(i), y(i)) = " +
					"(&1 - a) * price_distance(«integers», p, x(i), y(i))",
			},
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				inJ := d.Assume()
				priced := d.Have(
					"the price distance is the Euclidean one scaled by "+
						"log 2, which the mixed site splits as a and 1 − a",
					"price_distance(«integers», p, x(i), «mix»(i)) = a * price_distance(«integers», p, x(i), y(i)) ∧ "+
						"price_distance(«integers», p, «mix»(i), y(i)) = "+
						"(&1 - a) * price_distance(«integers», p, x(i), y(i))",
					SplitConjAll(
						Case(
							"from x(i) the mixed site is a times the distance away",
							ByArith(inJ, legs.At(i), mixIn.At(i), distances.At(i), spectral[2])),
						Case(
							"from y(i) it is 1 − a times it",
							ByArith(inJ, legs.At(i), mixIn.At(i), distances.At(i), spectral[2]))))
				d.Show(
					"the three sites lie in the plane",
					By(inJ, legs.At(i), mixIn.At(i), priced))
			}))
		convexity := arg.Have(
			"over the integral elements the value of U at the mixed "+
				"sites is at most the combination of its values at x and y",
			"p(site_group(«integers», U, «mix»)) ≤ "+
				"(&1 - a) * p(site_group(«integers», U, x)) + a * p(site_group(«integers», U, y))",
			By(
				spectral[0],
				spectral[1],
				given[2],
				integralNonzero,
				aNonneg,
				aAtMostOne,
				geodesics,
				placement_convexity.CommonFractionConvexity.At(integers, plane, p, J, U, x, y, mix, a)))
		sameGroup := arg.Have(
			"grouping reads only the zero, which the integral elements share with K",
			"∀u:num → num → real. site_group(«integers», U, u) = site_group(field_ring(K), U, u)",
			By(index_placement.SiteGroupDef, module_record.RestrictRingDef))
		shifts := arg.Have(
			"U's values at x, at y and at the mixed sites are ν(c) more than T's",
			"p(site_group(«integers», U, x)) = ν(c) + p(site_group(field_ring(K), T, x)) ∧ "+
				"p(site_group(«integers», U, y)) = ν(c) + p(site_group(field_ring(K), T, y)) ∧ "+
				"p(site_group(«integers», U, «mix»)) = ν(c) + p(site_group(field_ring(K), T, «mix»))",
			By(sameGroup, given[3], mixIn, legs))
		arg.Show(
			"the shift by ν(c) cancels, the weights adding to one",
			ByArith(convexity, shifts))
	}),
})}

// TranslationBounded — translating all legs of a fixed nonzero tensor by one vector keeps the
// value of a tensor functional bounded above. A nonzero c makes c·T integral and shifts its value
// by ν(c) at every placement; IntegralPlacedSoftBound bounds c·T at the legs translated by v,
// inside the translate by v of the sites of the legs and the origin, by the width of that set and
// the coefficients of c·T; and translation does not change the width. The origin is added because
// J may be empty and IntegralPlacedSoftBound asks for a nonempty set of sites.
var TranslationBounded = translationBoundedThm{family.Add(registry.ProofEntry{
	Name: "TranslationBounded",
	Key:  "prop_815605ae11f98cff",
	Reading: "The legs of T are indexed by J and sit at the points x(i) of the plane; " +
		"the translate by v moves every leg to x(i) + v. One bound B serves every v.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, T)",
			"site_nonzero(field_ring(K), T)",
			"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane",
		},
		Conclusion: "∃B:real. ∀v:(num → real). " +
			"    v ∈ vec_plane ⇒ p(site_group(field_ring(K), T, λi:num. λk:num. x(i, k) + v(k))) ≤ B",
		Abbrev: Abbrev{
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, Fun[Nat, Real]],
		functional, onT, nonzero, legs Fact,
	) {
		_, scaling := arg.ObtainAs[A](
			"a nonzero c of K that makes T integral and shifts "+
				"its value by ν(c) at every placement in the plane",
			"∃c:A. "+
				"    c ∈ K.carrier ∧ "+
				"    c ≠ K.zero ∧ "+
				"    site_tensor_on(«integers», "+
				"        J, "+
				"        site_tensor_of(T.labels, λl:num → num → num. c * T.coeff(l))) ∧ "+
				"    (∀u:num → num → real. "+
				"        (∀i:num. i ∈ J ⇒ u(i) ∈ vec_plane) ⇒ "+
				"        p(site_group(field_ring(K), "+
				"                site_tensor_of(T.labels, λl:num → num → num. c * T.coeff(l)), "+
				"                u)) = "+
				"        ν(c) + p(site_group(field_ring(K), T, u)))",
			By(functional, onT, nonzero, IntegralScaling))
		G, GDef := arg.LetAs[SiteTensor[A, Nat]](
			"G", "site_tensor_of(T.labels, λl:num → num → num. c * T.coeff(l))")
		given := arg.Conjuncts(
			scaling,
			"c lies in K",
			"c is not zero",
			"G = c·T is a tensor on J over the integral elements",
			"and its value is ν(c) more than T's at every placement in the plane")
		isField := arg.Have(
			"K is a field",
			"field_on(K)",
			By(functional, TensorFunctionalDef))
		scaledNonzero := arg.Have(
			"G is nonzero: where T's coefficient is not zero, G's is c times it, a product of nonzero elements",
			"site_nonzero(field_ring(K), G)",
			By(
				GDef,
				nonzero,
				onT,
				given[0],
				given[1],
				site_tensor.SiteNonzeroDef,
				site_tensor.OnCoeffIn.Read(field.RingOn.Read(isField)),
				field.MulEqZeroOn.Read(isField),
				field.FieldRingDef))
		S, SDef := arg.LetAs[Set[Fun[Nat, Real]]]("S", "insert(λk:num. &0, image(x, J))")
		plane := arg.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
		legSites := arg.TermAs[Set[Fun[Nat, Real]]]("image(x, J)")
		originPoint := arg.TermAs[Fun[Nat, Real]]("λk:num. &0")
		origin := arg.Have(
			"the origin is a point of the plane",
			"(λk:num. &0) ∈ vec_plane",
			BySets(vec_space.VecDef))
		sites := arg.Have(
			"the sites of the legs and the origin form a finite nonempty set S of the plane",
			"finite(S) ∧ S ≠ ∅ ∧ S ⊆ vec_plane",
			SplitConjAll(
				Case(
					"finitely many legs have finitely many sites",
					By(SDef, onT, site_tensor.OnFinite, finite_set.FiniteImage, finite_set.FiniteInsert)),
				Case(
					"S holds the origin",
					By(SDef, set_algebra.InsertNotEmpty)),
				Case(
					"the sites of the legs are points of the plane, and so is the origin",
					By(
						SDef,
						legs,
						origin,
						At(set_image.ImageSubsetIff, x, J, plane),
						At(set_order.InsertSubset, legSites, plane, originPoint)))))
		arg.Take(arg.TermAs[Real](
			"plane_width(S) * " +
				"log(Σ_{t∈{t:num → num → num | G.coeff(t) ≠ K.zero}} exp(ν(G.coeff(t)) / plane_width(S))) - " +
				"ν(c)"))
		arg.Show(
			"at every translate the value is at most the placed bound at S, less ν(c)",
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Real]]("v")
				inPlane := b.Assume()
				shift := b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λu:num → real. λk:num. u(k) + v(k)")
				moved := b.TermAs[Fun[Nat, Fun[Nat, Real]]]("λi:num. λk:num. x(i, k) + v(k)")
				U, UDef := b.LetAs[Set[Fun[Nat, Real]]]("U", "image(λu:num → real. λk:num. u(k) + v(k), S)")
				width := b.Have(
					"translation keeps the width",
					"plane_width(U) = plane_width(S)",
					By(
						UDef,
						sites,
						tensor_mean_width.PlaneWidthTranslate.At(S, v),
						At(set_image.SimpleImage, shift, S)))
				shiftIn := b.Have(
					"translating by v keeps a point in the plane: past the second coordinate both vanish",
					"∀u:num → real. u ∈ vec_plane ⇒ (λk:num. u(k) + v(k)) ∈ vec_plane",
					Simp(Fwd(euclidean.VecPlaneDef), Fwd(vec_space.VecDef)),
					BySets(
						inPlane,
						real_construction.AddLeftId,
						At(vec_space.VecDef, b.TermAs[Real]("&0"), b.TermAs[Nat]("2"), v)))
				translated := b.Have(
					"U is finite and nonempty",
					"finite(U) ∧ U ≠ ∅",
					By(
						Normalized,
						UDef,
						sites,
						At(finite_set.FiniteImage, shift, S),
						At(set_image.ImageEqEmpty, shift, S)))
				holds := b.Have(
					"U lies in the plane and holds the translated legs",
					"U ⊆ vec_plane ∧ image(λi:num. λk:num. x(i, k) + v(k), J) ⊆ U",
					BySets(UDef, SDef, sites, shiftIn))
				movedIn := b.Have(
					"the translated legs are points of the plane",
					"∀i:num. i ∈ J ⇒ (λk:num. x(i, k) + v(k)) ∈ vec_plane",
					By(shiftIn, legs))
				bound := b.Have(
					"so the placed bound in U holds for G at the translated legs, and U has the width of S",
					"p(site_group(field_ring(K), G, λi:num. λk:num. x(i, k) + v(k))) ≤ "+
						"plane_width(S) * "+
						"log(Σ_{t∈{t:num → num → num | G.coeff(t) ≠ K.zero}} exp(ν(G.coeff(t)) / plane_width(S)))",
					By(
						functional,
						given[2],
						scaledNonzero,
						translated,
						holds,
						width,
						At(IntegralPlacedSoftBound, K, ν, p, J, G, moved, U)))
				b.Show(
					"at the translated legs G's value is ν(c) more than T's, and the shift moves to the other side",
					ByArith(bound, given[3].At(moved), movedIn))
			}))
	}),
})}

// TensorFunctionalMotion — the value of a tensor functional at a fixed nonzero tensor is jointly
// convex in the sites of its legs, and does not change when every leg is moved by one vector v of
// the plane. Convexity is TensorFunctionalConvexity. For the translation, the value g(t) with the
// legs moved by t·v is a convex function of t on the whole line, the legs moved by a mix of two
// multiples of v being the same mix of the two moved placements; and it is bounded above, one
// bound serving every translate. A convex function on the line bounded above is constant, so
// g(1) = g(0).
var TensorFunctionalMotion = tensorFunctionalMotionThm{family.Add(registry.ProofEntry{
	Name: "TensorFunctionalMotion",
	Key:  "prop_ecf69f619c836763",
	Reading: "The value of a tensor functional at a fixed nonzero tensor is jointly convex " +
		"in the sites of its legs, and does not change when all legs are translated by one vector.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x y:(num → num → real). " +
			"∀v:(num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, T)",
			"site_nonzero(field_ring(K), T)",
			"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane ∧ y(i) ∈ vec_plane",
			"v ∈ vec_plane",
			"&0 ≤ a",
			"a ≤ &1",
		},
		Conclusion: "p(site_group(field_ring(K), T, λi:num. λk:num. (&1 - a) * x(i, k) + a * y(i, k))) ≤ " +
			"(&1 - a) * p(site_group(field_ring(K), T, x)) + a * p(site_group(field_ring(K), T, y)) ∧ " +
			"p(site_group(field_ring(K), T, λi:num. λk:num. x(i, k) + v(k))) = " +
			"p(site_group(field_ring(K), T, x))",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		x, y *Arrow[Nat, Fun[Nat, Real]],
		v *Arrow[Nat, Real],
		a *Expr[Real],
		functional, onT, nonzero, legs, vInPlane, aNonneg, aAtMostOne Fact,
	) {
		zero := arg.TermAs[Real]("&0")
		one := arg.TermAs[Real]("&1")
		two := arg.TermAs[Nat]("2")
		g, gDef := arg.LetAs[Fun[Real, Real]](
			"g", "λt:real. p(site_group(field_ring(K), T, λi:num. λk:num. x(i, k) + t * v(k)))")
		multiples := arg.Have(
			"the multiples of v are points of the plane",
			"∀t:real. (λk:num. t * v(k)) ∈ vec_plane",
			Derive(func(b *Argument) {
				b.FixAs[Real]("t")
				b.Show(
					"past the second coordinate v vanishes, and so does t·v",
					Simp(Fwd(euclidean.VecPlaneDef), Fwd(vec_space.VecDef)),
					ByArith(vInPlane, At(vec_space.VecDef, zero, two, v)))
			}))
		moved := arg.Have(
			"so are the legs moved by them",
			"∀t:real. ∀i:num. i ∈ J ⇒ (λk:num. x(i, k) + t * v(k)) ∈ vec_plane",
			Derive(func(b *Argument) {
				b.FixAs[Real]("t")
				i := b.FixAs[Nat]("i")
				inJ := b.Assume()
				b.Show(
					"past the second coordinate x(i) and v vanish, and so does x(i) + t·v",
					Simp(Fwd(euclidean.VecPlaneDef), Fwd(vec_space.VecDef)),
					ByArith(
						legs.At(i),
						inJ,
						vInPlane,
						At(vec_space.VecDef, zero, two, b.TermAs[Fun[Nat, Real]]("x(i)")),
						At(vec_space.VecDef, zero, two, v)))
			}))
		convex := arg.Have(
			"g is convex on the line: moving the legs by a mix of "+
				"s·v and t·v mixes the placements moved by s·v and by t·v",
			"real_convex_on(𝕌, g)",
			Simp(Fwd(real_convex.RealConvexOnDef)),
			Derive(func(b *Argument) {
				b.FixAs[Real]("s")
				b.FixAs[Real]("t")
				c := b.FixAs[Real]("c")
				weights := b.Assume()
				b.Show(
					"joint convexity between the legs moved by t·v and by s·v, at the weight c",
					ByArith(
						moved,
						gDef,
						weights,
						functional,
						onT,
						nonzero,
						At(
							TensorFunctionalConvexity,
							K,
							ν,
							p,
							J,
							T,
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("λi:num. λk:num. x(i, k) + t * v(k)"),
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("λi:num. λk:num. x(i, k) + s * v(k)"),
							c)))
			}))
		B, translates := arg.ObtainAs[Real](
			"one bound B for the value at every translate of the legs by a point of the plane",
			"∃B:real. ∀w:num → real. "+
				"    w ∈ vec_plane ⇒ p(site_group(field_ring(K), T, λi:num. λk:num. x(i, k) + w(k))) ≤ B",
			By(functional, onT, nonzero, legs, At(TranslationBounded, K, ν, p, J, T, x)))
		bounded := arg.Have(
			"g is bounded above by B, each t·v being a point of the plane",
			"∃B:real. ∀t:real. g(t) ≤ B",
			Witness(B),
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				b.Show(
					"the translate by t·v",
					By(translates.At(b.TermAs[Fun[Nat, Real]]("λk:num. t * v(k)")), gDef, multiples.At(t)))
			}))
		constant := arg.Have(
			"a convex function on the line bounded above is constant: g(1) = g(0)",
			"g(&1) = g(&0)",
			By(convex, bounded, real_convex.ConvexBoundedAboveConstant.At(g, one, zero)))
		arg.Show(
			"the value is jointly convex in the sites, and moving every leg by v keeps it",
			SplitConj(
				Case(
					"joint convexity",
					By(functional, onT, nonzero, legs, aNonneg, aAtMostOne, TensorFunctionalConvexity)),
				Case(
					"g(1) is the value at the legs moved by v, and g(0) the value at x",
					ByArith(gDef, constant))))
	}),
})}
