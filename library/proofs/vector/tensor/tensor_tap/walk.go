// walk.go — one more tap along the walk from a to b, a point of Z: the tap at the point k + 1 of
// the walk costs at most half the increase of the width from Z with the point k to Z with the point
// k + 2.
//
// Taps along the path from a point of Z to b: the value with k of them against the value with the
// first two.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

// TapWalkPadded — with taps of g at the points 1 to k of the walk from a to b, k ≥ 2, the tap at
// the point k + 1 raises the value by at most half the increase of the width from Z with the points
// k and k - 2 of the walk to it with the point k + 2, times log q. T with k taps has explicit taps
// of g at Z and at the points 1 to k, so at the points k and k - 2, the point 0 being a itself, in
// Z. T with k + 1 taps is T with k taps and one more tap (tensor_family.SiteTappedStep). The point
// k + 1 is the midpoint of the points k and k + 2, and its step from the point k is half the step
// from the point k - 2 to the point k, so PaddedTapBound at t = 1/2, with x the point k + 2, a the
// point k and e the point k - 2, bounds the new value; where the legs past the new tap stand
// changes no grouped tensor (index_placement.GroupCongruence).
var TapWalkPadded = tapWalkPaddedThm{family.Add(registry.ProofEntry{
	Name: "TapWalkPadded",
	Key:  "prop_2d0f878602362625",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q n k:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"site_explicit_taps(field_ring(K), m, T, z, g, Z)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"a ∈ Z",
			"b ∈ vec_plane",
			"2 ≤ k",
		},
		Conclusion: "p(«placed»(k + 1)) ≤ " +
			"p(«placed»(k)) + " +
			"&1 / &2 * (plane_width(«readable» ∪ {«path»(k + 2)}) - plane_width(«readable»)) * log(&q)",
		Abbrev: Abbrev{
			// The sites of the legs: T's at z, the tap m + j at the point j + 1 of the walk.
			{Name: "sites", Text: "λj:num. COND(j < m, z(j), «path»(j - m + 1))"},
			// The k taps placed at the points 1 to k of the walk, T at z.
			{Name: "placed", Text: "λk:num. site_group(field_ring(K), «tapped»(k), «sites»)"},
			// The sites where T with k taps has explicit taps of g and the next tap uses: Z and the
			// points k and k - 2 of the walk.
			{Name: "readable", Text: "Z ∪ {«path»(k), «path»(k - 2)}"},
			// g read at the choice cut at m.
			{Name: "gCut", Text: "λy:(num → num → num). g(label_cut(m, y))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Where T with k taps is not zero, the taps carry g and T is not zero at the cut choice.
		support := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀m q k:num. " +
				"∀T:site_tensor(A, num). " +
				"∀g:((num → num → num) → num). " +
				"∀y:(num → num → num).",
			Hypotheses: []string{"«tapped»(k).coeff(y) ≠ K.zero"},
			Conclusion: "«tapCondition»(k, y) ∧ T.coeff(label_cut(m, y)) ≠ K.zero",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			m, q, k *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			g *Arrow[Op[Nat], Nat],
			y *Arrow2[Nat, Nat, Nat],
			nonzero Fact,
		) {
			arg.Show(
				"the coefficient of T with k taps is T's at the cut "+
					"choice where the taps carry g, and zero elsewhere",
				By(nonzero))
		})
		// T with k taps has explicit taps of g at each point of Z, at a leg of T, and at the points k
		// and k - 2 of the walk, at the taps standing there.
		explicitReads := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀m q n k:num. " +
				"∀T:site_tensor(A, num). " +
				"∀z:(num → num → real). " +
				"∀g:((num → num → num) → num). " +
				"∀Z:set(num → real). " +
				"∀a b:(num → real).",
			Hypotheses: []string{
				"site_explicit_taps(field_ring(K), m, T, z, g, Z)",
				"a ∈ Z",
				"2 ≤ k",
			},
			Conclusion: "site_explicit_taps(field_ring(K), m + k, «tapped»(k), «sites», «gCut», «readable»)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			m, q, n, k *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			z *Arrow2[Nat, Nat, Real],
			g *Arrow[Op[Nat], Nat],
			Z *Expr[Set[Fun[Nat, Real]]],
			a, b *Arrow[Nat, Real],
			taps, aIn, twoTaps Fact,
		) {
			readsZ := arg.Unfolded(taps, site_tensor.SiteExplicitTapsDef)
			supported := arg.Have(
				"where T with k taps is not zero, the taps carry g and T is not zero at the cut choice",
				Statement{
					Binders:    "∀y:(num → num → num).",
					Hypotheses: []string{"«tapped»(k).coeff(y) ≠ K.zero"},
					Conclusion: "«tapCondition»(k, y) ∧ T.coeff(label_cut(m, y)) ≠ K.zero",
				},
				By(At(support, K, m, q, k, T, g)))
			readsAtZ := arg.Have(
				"T with k taps reads g explicitly at each point of Z, at the leg of T standing there",
				Statement{
					Binders:    "∀c:(num → real).",
					Hypotheses: []string{"c ∈ Z"},
					Conclusion: "∃j:num. " +
						"    j < m + k ∧ " +
						"    «sites»(j) = c ∧ " +
						"    (∀y:(num → num → num). «tapped»(k).coeff(y) ≠ K.zero ⇒ y(j) = number_label(«gCut»(y)))",
				},
				Derive(func(d *Argument) {
					point := d.FixAs[Fun[Nat, Real]]("c")
					inZ := d.Assume()
					l, leg := d.UnpackAs[Nat](GroupPremises(inZ, readsZ.At(point)), "l")
					parts := d.Conjuncts(
						leg,
						"l is a leg of T",
						"standing at c",
						"and reading g wherever T is not zero")
					keptAtL := d.Have(
						"the cut at m keeps the leg l of T",
						"∀y:(num → num → num). label_cut(m, y)(l) = y(l)",
						Simp(Fwd(tensor_family.LabelCutDef)),
						ByArith(parts[0]))
					d.Take(l)
					d.Show(
						"the leg l of T, which the taps keep",
						ByArith(parts[2], supported, keptAtL, parts[0], parts[1]))
				}))
			readsOnWalk := arg.Have(
				"and at each point x + 1 of the walk with x below k, at the tap m + x",
				Statement{
					Binders:    "∀x:num.",
					Hypotheses: []string{"x < k"},
					Conclusion: "∃j:num. " +
						"    j < m + k ∧ " +
						"    «sites»(j) = «path»(x + 1) ∧ " +
						"    (∀y:(num → num → num). «tapped»(k).coeff(y) ≠ K.zero ⇒ y(j) = number_label(«gCut»(y)))",
				},
				Derive(func(d *Argument) {
					d.FixAs[Nat]("x")
					early := d.Assume()
					d.Take(d.TermAs[Nat]("m + x"))
					d.Show(
						"the tap m + x stands at the point x + 1 and carries g",
						ByArith(supported, early))
				}))
			arg.Do(Simp(Fwd(site_tensor.SiteExplicitTapsDef)))
			point := arg.FixAs[Fun[Nat, Real]]("c")
			inReadable := arg.Assume()
			arg.Cases(arg.TermAs[Bool]("c ∈ Z"))
			arg.When(
				"a point of Z",
				func(e *Argument, inZ Fact) {
					e.Show(
						"read at a leg of T",
						By(inZ, readsAtZ.At(point)))
				})
			arg.Otherwise(
				"a point of the walk",
				func(e *Argument, offZ Fact) {
					e.Cases(e.TermAs[Bool]("c = «path»(k)"))
					e.When(
						"the point k, which is (k - 1) + 1",
						func(f *Argument, atK Fact) {
							f.Show(
								"read at the tap m + k - 1",
								ByArith(atK, twoTaps, readsOnWalk.At(f.TermAs[Nat]("k - 1"))))
						})
					e.Otherwise(
						"the point k - 2",
						func(f *Argument, offK Fact) {
							atEarlier := f.Have(
								"c is the point k - 2",
								"c = «path»(k - 2)",
								BySets(offK, offZ, inReadable))
							started := f.Unless(
								f.TermAs[Bool]("k = 2"),
								"the point 0 is a, which lies in Z, and c does not",
								Given(func(h *Argument, start Fact) {
									atA := h.Have(
										"c is a",
										"c = a",
										Funext(),
										ByArith(atEarlier, start))
									h.Do(By(offZ, atA, aIn))
								}))
							f.Show(
								"read at the tap m + k - 3",
								ByArith(atEarlier, started, twoTaps, readsOnWalk.At(f.TermAs[Nat]("k - 3"))))
						})
				})
		})
		// Where the legs past the new tap stand changes no grouped tensor: placing the tap k + 1 at
		// the point k + 1 of the walk is placing it at its site.
		atItsSite := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀m q n k:num. " +
				"∀T:site_tensor(A, num). " +
				"∀z:(num → num → real). " +
				"∀g:((num → num → num) → num). " +
				"∀a b:(num → real).",
			Hypotheses: []string{
				"site_tensor_on(field_ring(K), {j:num | j < m + k + 1}, «tapped»(k + 1))",
			},
			Conclusion: "site_group(field_ring(K), " +
				"    «tapped»(k + 1), " +
				"    λj:num. COND(j < m + k, «sites»(j), «path»(k + 1))) = " +
				"«placed»(k + 1)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			m, q, n, k *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			z *Arrow2[Nat, Nat, Real],
			g *Arrow[Op[Nat], Nat],
			a, b *Arrow[Nat, Real],
			onMore Fact,
		) {
			fieldRing := arg.TermAs[RingOps[A]]("field_ring(K)")
			moreTapped := arg.TermAs[SiteTensor[A, Nat]]("«tapped»(k + 1)")
			sites := arg.TermAs[Fun2[Nat, Nat, Real]]("«sites»")
			outside := arg.Have(
				"T with k + 1 taps has the empty label alone off its legs",
				"∀j:num. j ∉ {j:num | j < m + k + 1} ⇒ «tapped»(k + 1).labels(j) = {λl:num. 0}",
				By(onMore, site_tensor.OnOutside))
			agree := arg.Have(
				"on its legs the sites with the new tap at the point k + 1 are the sites",
				"∀j:num. j ∈ {j:num | j < m + k + 1} ⇒ COND(j < m + k, «sites»(j), «path»(k + 1)) = «sites»(j)",
				Derive(func(d *Argument) {
					d.FixAs[Nat]("j")
					within := d.Assume()
					d.Cases(d.TermAs[Bool]("j < m + k"))
					d.When(
						"a leg below the new tap",
						func(e *Argument, before Fact) {
							e.Show(
								"it keeps its site",
								By(before))
						})
					d.Otherwise(
						"the new tap m + k, whose site is the point (m + k) - m + 1",
						func(e *Argument, after Fact) {
							e.Show(
								"which is the point k + 1",
								ByArith(after, within))
						})
				}))
			arg.Show(
				"so the two placements group T with k + 1 taps alike",
				By(
					outside,
					agree,
					index_placement.GroupCongruence.At(
						fieldRing,
						arg.TermAs[Set[Nat]]("{j:num | j < m + k + 1}"),
						moreTapped,
						arg.TermAs[Fun2[Nat, Nat, Real]]("λj:num. COND(j < m + k, «sites»(j), «path»(k + 1))"),
						sites)))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			m, q, n, k *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			z *Arrow2[Nat, Nat, Real],
			g *Arrow[Op[Nat], Nat],
			Z *Expr[Set[Fun[Nat, Real]]],
			a, b *Arrow[Nat, Real],
			functional tensor_functional.TensorFunctionalFact[on.K],
			onT, nonzeroT, legsInPlane, taps, below, aIn, bPlane, twoTaps Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))
			fieldRing := arg.TermAs[RingOps[A]]("field_ring(K)")
			tapped := arg.TermAs[SiteTensor[A, Nat]]("«tapped»(k)")
			sites := arg.TermAs[Fun2[Nat, Nat, Real]]("«sites»")
			near := arg.TermAs[Fun[Nat, Real]]("«path»(k)")
			far := arg.TermAs[Fun[Nat, Real]]("«path»(k + 2)")
			readable := arg.TermAs[Set[Fun[Nat, Real]]]("«readable»")
			gCut := arg.TermAs[Fun[Op[Nat], Nat]]("«gCut»")

			zPlane := arg.Have(
				"the points of Z are sites of legs of T, which stand in the plane",
				"Z ⊆ vec_plane",
				By(
					taps,
					legsInPlane,
					site_tensor.SiteExplicitTapsWithin.At(
						fieldRing,
						m,
						T,
						z,
						g,
						Z,
						arg.TermAs[Set[Fun[Nat, Real]]]("vec_plane"))))
			walkPlane := arg.Have(
				"every point of the walk is a mixture of a and b, so lies in the plane",
				"∀x:num. «path»(x) ∈ vec_plane",
				Derive(func(d *Argument) {
					d.FixAs[Nat]("x")
					mixture := d.Have(
						"the point x is the mixture of a and b at the weight x/n",
						"«path»(x) = (λl:num. (&1 - &x / &n) * a(l) + &x / &n * b(l))",
						Funext(),
						ByArith())
					d.Show(
						"a and b lie in the plane",
						BySets(mixture, aIn, bPlane, zPlane, At(euclidean.PlaneMix, d.TermAs[Real]("&x / &n"), a, b)))
				}))

			supported := arg.Have(
				"where T with k taps is not zero, the taps carry g and T is not zero at the cut choice",
				Statement{
					Binders:    "∀y:(num → num → num).",
					Hypotheses: []string{"«tapped»(k).coeff(y) ≠ K.zero"},
					Conclusion: "«tapCondition»(k, y) ∧ T.coeff(label_cut(m, y)) ≠ K.zero",
				},
				By(At(support, K, m, q, k, T, g)))
			readsAll := arg.Have(
				"T with k taps has explicit taps of g at each point of Z and at the points k and k - 2 of the walk",
				"site_explicit_taps(field_ring(K), m + k, «tapped»(k), «sites», «gCut», «readable»)",
				By(taps, aIn, twoTaps, At(explicitReads, K, m, q, n, k, T, z, g, Z, a, b)))
			onMore := arg.Have(
				"T with k + 1 taps is a tensor on its m + k + 1 legs",
				"site_tensor_on(field_ring(K), {j:num | j < m + k + 1}, «tapped»(k + 1))",
				ByArith(
					isField,
					onT,
					below,
					At(tensor_family.TappedTensorOn, K, m, q, arg.TermAs[Nat]("k + 1"), T, g)))
			onTaps := arg.Have(
				"T with k taps is a tensor on its m + k legs",
				"site_tensor_on(field_ring(K), {j:num | j < m + k}, «tapped»(k))",
				By(isField, onT, below, At(tensor_family.TappedTensorOn, K, m, q, k, T, g)))
			nonzeroTaps := arg.Have(
				"and is not zero",
				"site_nonzero(field_ring(K), «tapped»(k))",
				By(onT, nonzeroT, At(tensor_family.TappedTensorNonzero, K, m, q, k, T, g)))
			oneMore := arg.Have(
				"T with k + 1 taps is T with k taps and one more tap at m + k, of g at the cut choice",
				"«tapped»(k + 1) = site_tapped(field_ring(K), m + k, q, 1, «tapped»(k), «gCut»)",
				By(At(tensor_family.SiteTappedStep, K, m, q, k, T, g)))
			legsPlane := arg.Have(
				"the sites of the legs below m + k lie in the plane",
				"∀j:num. j < m + k ⇒ «sites»(j) ∈ vec_plane",
				By(walkPlane, legsInPlane))
			gBelow := arg.Have(
				"g at the cut choice is below q where T with k taps is not zero",
				"∀y:(num → num → num). «tapped»(k).coeff(y) ≠ K.zero ⇒ «gCut»(y) < q",
				By(below, supported))
			ends := arg.Have(
				"the points k and k - 2 are among the readable sites",
				"«path»(k) ∈ «readable» ∧ «path»(k - 2) ∈ «readable»",
				BySets())
			twoBefore := arg.Have(
				"the point k - 2 lies two steps before the point k",
				"&(k - 2) + &2 = &k",
				By(
					arg.Have(
						"k - 2 + 2 is k",
						"k - 2 + 2 = k",
						ByArith(twoTaps)),
					real_construction.OfNumAdd.At(arg.TermAs[Nat]("k - 2"), arg.TermAs[Nat]("2"))))
			collinear := arg.Have(
				"the point k + 1 is the midpoint of the points k and k + 2, "+
					"its step from the point k half the step from the point k - 2",
				"(∀l:num. «path»(k + 1, l) = &1 / &2 * «path»(k + 2, l) + (&1 - &1 / &2) * «path»(k, l)) ∧ "+
					"(∀l:num. «path»(k + 1, l) - «path»(k, l) = (&1 - &1 / &2) * («path»(k, l) - «path»(k - 2, l)))",
				ByArith(twoBefore))
			halfBound := arg.Have(
				"so PaddedTapBound at t = 1/2, with x the point k + 2, a the point "+
					"k and e the point k - 2, bounds the new tap at the point k + 1",
				"p(site_group(field_ring(K), "+
					"        «tapped»(k + 1), "+
					"        λj:num. COND(j < m + k, «sites»(j), «path»(k + 1)))) ≤ "+
					"p(site_group(field_ring(K), «tapped»(k), «sites»)) + "+
					"&1 / &2 * (plane_width(«readable» ∪ {«path»(k + 2)}) - plane_width(«readable»)) * log(&q)",
				oneMore.Rw(),
				By(
					functional,
					onTaps,
					nonzeroTaps,
					legsPlane,
					readsAll,
					gBelow,
					ends,
					walkPlane.At(arg.TermAs[Nat]("k + 2")),
					collinear,
					At(
						PaddedTapBound,
						K,
						ν,
						p,
						arg.TermAs[Nat]("m + k"),
						q,
						tapped,
						sites,
						gCut,
						readable,
						near,
						arg.TermAs[Fun[Nat, Real]]("«path»(k - 2)"),
						far,
						arg.TermAs[Fun[Nat, Real]]("«path»(k + 1)"),
						arg.TermAs[Real]("&1 / &2"))))
			regrouped := arg.Have(
				"so placing the new tap at the point k + 1 is placing it at its site",
				"site_group(field_ring(K), "+
					"    «tapped»(k + 1), "+
					"    λj:num. COND(j < m + k, «sites»(j), «path»(k + 1))) = "+
					"site_group(field_ring(K), «tapped»(k + 1), «sites»)",
				By(onMore, At(atItsSite, K, m, q, n, k, T, z, g, a, b)))
			arg.Show(
				"the half bound at the regrouped tensor",
				ByArith(regrouped, halfBound))
		})
	}),
})}

// TapWalkStep — with taps of g at the points 1 to k of the walk from a to b, k ≥ 2, the tap at the
// point k + 1 raises the value by at most half of W(k + 2) - W(k) times log q. The tap costs at most
// half the increase of the width from Z with the points k and k - 2 of the walk to it with the point
// k + 2 (TapWalkPadded). The points k and k - 2 lie on the segment from a to the point k + 2, so they
// do not widen Z with that point (tensor_mean_width.WidthConvexPoint), and Z with the points k and
// k - 2 is at least as wide as Z with the point k (tensor_mean_width.PlaneWidthMonotone); log q is not
// negative.
var TapWalkStep = tapWalkStepThm{family.Add(registry.ProofEntry{
	Name: "TapWalkStep",
	Key:  "prop_19035b96d440abe9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q n k:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"site_explicit_taps(field_ring(K), m, T, z, g, Z)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"a ∈ Z",
			"b ∈ vec_plane",
			"2 ≤ k",
		},
		Conclusion: "p(«placed»(k + 1)) ≤ p(«placed»(k)) + («W»(k + 2) - «W»(k)) / &2 * log(&q)",
		Abbrev: Abbrev{
			// The sites of the legs: T's at z, the tap m + j at the point j + 1 of the walk.
			{Name: "sites", Text: "λj:num. COND(j < m, z(j), «path»(j - m + 1))"},
			// The k taps placed at the points 1 to k of the walk, T at z.
			{Name: "placed", Text: "λk:num. site_group(field_ring(K), «tapped»(k), «sites»)"},
			// The width of Z with the point i of the walk.
			{Name: "W", Text: "λi:num. plane_width(Z ∪ {«path»(i)})"},
			// The sites where T with k taps has explicit taps of g and the next tap uses: Z and the
			// points k and k - 2 of the walk.
			{Name: "readable", Text: "Z ∪ {«path»(k), «path»(k - 2)}"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, q, n, k *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Op[Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		a, b *Arrow[Nat, Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		onT, nonzeroT, legsInPlane, taps, below, aIn, bPlane, twoTaps Fact,
	) {
		far := arg.TermAs[Fun[Nat, Real]]("«path»(k + 2)")
		readable := arg.TermAs[Set[Fun[Nat, Real]]]("«readable»")
		earlier := arg.TermAs[Nat]("k - 2")

		finiteZ := arg.Have(
			"Z is finite, each of its points the site of one of the m legs of T",
			"finite(Z)",
			By(
				taps,
				site_tensor.SiteExplicitTapsFinite.At(arg.TermAs[RingOps[A]]("field_ring(K)"), m, T, z, g, Z)))
		finiteReadable := arg.Have(
			"Z with two more points is finite",
			"finite(«readable»)",
			By(finiteZ, finite_set.FiniteUnion, finite_set.FiniteInsert, finite_set.FiniteSing))
		padded := arg.Have(
			"the tap at the point k + 1 costs at most half the increase of "+
				"the width from the readable sites to them with the point k + 2",
			"p(«placed»(k + 1)) ≤ "+
				"p(«placed»(k)) + "+
				"&1 / &2 * (plane_width(«readable» ∪ {«path»(k + 2)}) - plane_width(«readable»)) * log(&q)",
			By(
				functional,
				onT,
				nonzeroT,
				legsInPlane,
				taps,
				below,
				aIn,
				bPlane,
				twoTaps,
				At(TapWalkPadded, K, ν, p, m, q, n, k, T, z, g, Z, a, b)))
		// The widths.
		hull := arg.Have(
			"a point of the walk up to the point k + 2 does not "+
				"widen a finite set holding a and the point k + 2",
			Statement{
				Binders: "∀S:set(num → real). ∀x:num.",
				Hypotheses: []string{
					"finite(S)",
					"a ∈ S",
					"«path»(k + 2) ∈ S",
					"x ≤ k + 2",
				},
				Conclusion: "plane_width(S ∪ {«path»(x)}) ≤ plane_width(S)",
			},
			Derive(func(d *Argument) {
				S := d.FixAs[Set[Fun[Nat, Real]]]("S")
				d.FixAs[Nat]("x")
				held := d.Conjuncts(
					d.Assume(),
					"S is finite",
					"a lies in S",
					"so does the point k + 2",
					"x is at most k + 2")
				mixture := d.Have(
					"the point x is the mixture of a and the point k + 2 at the weight x/(k + 2)",
					"«path»(x) = (λl:num. (&1 - &x / &(k + 2)) * a(l) + &x / &(k + 2) * «path»(k + 2, l))",
					Funext(),
					ByArith())
				absorbs := d.Have(
					"S holds a and the point k + 2",
					"S ∪ {a} = S ∧ S ∪ {«path»(k + 2)} = S",
					BySets(held[1], held[2]))
				d.Show(
					"the width is convex in the added point",
					ByArith(
						held[0],
						held[3],
						mixture,
						absorbs,
						At(tensor_mean_width.WidthConvexPoint, S, a, far, d.TermAs[Real]("&x / &(k + 2)"))))
			}))
		include := arg.Have(
			"Z with the point k lies among the readable sites, and holds a",
			"Z ∪ {«path»(k)} ⊆ «readable» ∧ Z ∪ {«path»(k)} ≠ ∅",
			BySets(aIn))
		widthLow := arg.Have(
			"Z with the points k and k - 2 is at least as wide as Z with the point k",
			"«W»(k) ≤ plane_width(«readable»)",
			By(
				finiteReadable,
				include,
				At(
					tensor_mean_width.PlaneWidthMonotone,
					arg.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {«path»(k)}"),
					readable)))
		farEnd := arg.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {«path»(k + 2)}")
		nearEnd := arg.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {«path»(k + 2)} ∪ {«path»(k)}")
		withFar := arg.Have(
			"Z with the point k + 2 is a finite set holding a and the point k + 2",
			"finite(Z ∪ {«path»(k + 2)}) ∧ a ∈ Z ∪ {«path»(k + 2)} ∧ «path»(k + 2) ∈ Z ∪ {«path»(k + 2)}",
			BySets(finiteZ, aIn, finite_set.FiniteUnion, finite_set.FiniteSing))
		withNear := arg.Have(
			"so is it with the point k as well, and with the point "+
				"k - 2 too it is Z with the points k, k - 2 and k + 2",
			"finite(Z ∪ {«path»(k + 2)} ∪ {«path»(k)}) ∧ "+
				"a ∈ Z ∪ {«path»(k + 2)} ∪ {«path»(k)} ∧ "+
				"«path»(k + 2) ∈ Z ∪ {«path»(k + 2)} ∪ {«path»(k)} ∧ "+
				"«readable» ∪ {«path»(k + 2)} = Z ∪ {«path»(k + 2)} ∪ {«path»(k)} ∪ {«path»(k - 2)}",
			BySets(withFar, finite_set.FiniteUnion, finite_set.FiniteSing))
		widthHigh := arg.Have(
			"the points k and k - 2, on the segment from a to the point k + 2, do not widen Z with that point",
			"plane_width(«readable» ∪ {«path»(k + 2)}) ≤ «W»(k + 2)",
			ByArith(twoTaps, withFar, withNear, hull.At(farEnd, k), hull.At(nearEnd, earlier)))
		x, nonzeroAt := arg.UnpackAs[Op[Nat]](arg.Unfolded(nonzeroT, site_tensor.SiteNonzeroDef), "x")
		someLetter := arg.Have(
			"q is at least 1, g being below q where T is not zero",
			"1 ≤ q",
			ByArith(nonzeroAt, below.At(x)))
		scaled := arg.Have(
			"log q is not negative, so the comparison of the widths survives the factor log q",
			"(plane_width(«readable» ∪ {«path»(k + 2)}) - plane_width(«readable»)) * log(&q) ≤ "+
				"(«W»(k + 2) - «W»(k)) * log(&q)",
			ByArith(
				someLetter,
				widthLow,
				widthHigh,
				real_exp_log.LogNonneg.At(arg.TermAs[Real]("&q")),
				real_order_ring.LessEqMulRight.At(
					arg.TermAs[Real]("plane_width(«readable» ∪ {«path»(k + 2)}) - plane_width(«readable»)"),
					arg.TermAs[Real]("«W»(k + 2) - «W»(k)"),
					arg.TermAs[Real]("log(&q)"))))
		arg.Show(
			"the half bound with the widths compared",
			ByArith(padded, scaled))
	}),
})}

// TapWalkBound — taps of g along the path from a point a of Z to b, at the points i/n of the way:
// with k of them, the value exceeds the value with the first two by at most half of W(k + 1) +
// W(k) - W(3) - W(2) times log q, W(i) being the width of Z with the point i. By induction on k
// from 2: at 2 there is nothing to bound, and the tap at the point k + 1 costs at most half of
// W(k + 2) - W(k) (TapWalkStep), so the halves telescope.
var TapWalkBound = tapWalkBoundThm{family.Add(registry.ProofEntry{
	Name: "TapWalkBound",
	Key:  "prop_7ca9289feb6cfac7",
	Reading: "With explicit taps of g at the sites of Z and a point a of Z, taps of g at the first " +
		"k of the points a + (i/n)(b - a) give at most the value with the first two of them plus half " +
		"of W(k + 1) + W(k) - W(3) - W(2) times log q, W(i) being the width of Z with the i-th point.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q n k:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"site_explicit_taps(field_ring(K), m, T, z, g, Z)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"a ∈ Z",
			"b ∈ vec_plane",
			"2 ≤ k",
		},
		Conclusion: "p(«placed»(k)) ≤ " +
			"p(«placed»(2)) + («W»(k + 1) + «W»(k) - «W»(3) - «W»(2)) / &2 * log(&q)",
		Abbrev: Abbrev{
			// The k taps placed at the points 1 to k of the path, T at z.
			{Name: "placed", Text: "λk:num. " +
				"    site_group(field_ring(K), «tapped»(k), λj:num. COND(j < m, z(j), «path»(j - m + 1)))"},
			// The width of Z with the point i of the path.
			{Name: "W", Text: "λi:num. plane_width(Z ∪ {«path»(i)})"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, q, n, k *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Op[Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		a, b *Arrow[Nat, Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		onT, nonzeroT, legsInPlane, taps, below, aIn, bPlane, kLarge Fact,
	) {
		telescoped := arg.Have(
			"by induction on j, with j taps the value is at most the value "+
				"with two plus half of W(j + 1) + W(j) - W(3) - W(2) times log q",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"2 ≤ j"},
				Conclusion: "p(«placed»(j)) ≤ " +
					"p(«placed»(2)) + («W»(j + 1) + «W»(j) - «W»(3) - «W»(2)) / &2 * log(&q)",
			},
			Derive(func(d *Argument) {
				j := d.Binder("j")
				d.Induct(j)
				d.Base(
					"0 taps are not at least two",
					ByArith())
				d.Step(
					"the tap j + 1 costs at most half of W(j + 2) - W(j), and the halves telescope",
					func(e *Argument, earlier Fact) {
						atLeastTwo := e.Assume()
						e.Cases(e.TermAs[Bool]("j = 1"))
						e.When(
							"with two taps there is nothing to bound",
							func(f *Argument, two Fact) {
								f.Show(
									"the two sides agree",
									ByArith(two))
							})
						e.Otherwise(
							"with j + 1 taps, j at least 2",
							func(f *Argument, more Fact) {
								step := f.Have(
									"the tap j + 1 costs at most half of W(j + 2) - W(j) times log q",
									"p(«placed»(j + 1)) ≤ p(«placed»(j)) + («W»(j + 2) - «W»(j)) / &2 * log(&q)",
									By(
										functional,
										onT,
										nonzeroT,
										legsInPlane,
										taps,
										below,
										aIn,
										bPlane,
										f.Have(
											"j is at least 2",
											"2 ≤ j",
											ByArith(atLeastTwo, more)),
										At(TapWalkStep, K, ν, p, m, q, n, j, T, z, g, Z, a, b)))
								f.Show(
									"adding the cost of the tap j + 1 to the bound with j taps",
									ByArith(atLeastTwo, more, earlier, step))
							})
					})
			}))
		arg.Show(
			"at j = k",
			By(kLarge, telescoped.At(k)))
	}),
})}
