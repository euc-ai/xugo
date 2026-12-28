// ordinary_bound.go — one more tap of g raises the value of a grouped tensor by at most the growth
// of the width of its readsZ sites times log q.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OrdinaryTapBound — T has explicit taps of g at the sites of Z, which has a point a. Walk from a to
// b in n ≥ 3 steps, the point i of the walk a + (i/n)(b - a). The n taps along the walk bound T with
// one tap at b from above: moving the first onto the last (TapMovedOntoLast) and dropping those in
// between (TapsMonotone) leaves it. TapWalkBound bounds the n taps by the first two and half the
// growth W(n + 1) + W(n) - W(3) - W(2) of the widths W(i) of Z with the point i, times log q. The
// first two taps are the mixture, at weight 1/n, of two taps at a, where a tap is free
// (ReadableTapFree), and of taps at b and 2b - a (tensor_functional.TensorFunctionalConvexity). The
// point n + 1 is the same mixture of b and 2b - a, which bounds W(n + 1)
// (tensor_mean_width.WidthConvexPoint), and W(2), W(3) are at least the width of Z
// (tensor_mean_width.PlaneWidthMonotone). So n times the excess of the tap over the bound is at most
// a fixed amount for every n, and the excess is not positive (real_archimedean.NonposOfBoundedMultiples).
var OrdinaryTapBound = ordinaryTapBoundThm{family.Add(registry.ProofEntry{
	Name: "OrdinaryTapBound",
	Key:  "prop_42520792e009e782",
	Reading: "With explicit taps of g, a value below q, at every point of a nonempty " +
		"set Z of sites, one more tap of g at a site b of the plane raises the value of the " +
		"grouped tensor by at most the increase of the width from Z to Z with b, times log q.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀b:(num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀q:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"b ∈ vec_plane",
			"site_explicit_taps(field_ring(K), m, T, z, g, Z)",
			"Z ≠ ∅",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
		},
		Conclusion: "p(site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), b))) ≤ " +
			"p(site_group(field_ring(K), T, z)) + (plane_width(Z ∪ {b}) - plane_width(Z)) * log(&q)",
		Abbrev: Abbrev{
			// The point i/n of the way from a to b.
			{Name: "point", Text: "λa:(num → real). λn i:num. λl:num. a(l) + &i / &n * (b(l) - a(l))"},
			// T's legs at z and the taps at the points 1, 2, … of the walk from a to b in n steps.
			{Name: "walkSites", Text: "λa:(num → real). λn:num. λj:num. " +
				"    COND(j < m, z(j), «point»(a, n, j - m + 1))"},
			// The k taps placed at the points 1 to k of the walk, T at z.
			{Name: "alongPath", Text: "λa:(num → real). λn k:num. " +
				"    site_group(field_ring(K), «tapped»(k), «walkSites»(a, n))"},
			// The same placement with the first tap at b.
			{Name: "firstAtB", Text: "λa:(num → real). λn:num. λj:num. " +
				"    COND(j = m, b, COND(j < m, z(j), «point»(a, n, j - m + 1)))"},
			// The width of Z with the point i of the walk.
			{Name: "widthWith", Text: "λa:(num → real). λn i:num. plane_width(Z ∪ {«point»(a, n, i)})"},
			// The point 2b - a, as far beyond b as a lies before it.
			{Name: "reflected", Text: "λa:(num → real). λl:num. &2 * b(l) - a(l)"},
			// T's legs at z and two taps: both at a; at b and at 2b - a; and the mixture of the two
			// placements at the weight 1/n.
			{Name: "bothAtA", Text: "λa:(num → real). λj:num. COND(j < m + 1, COND(j < m, z(j), a), a)"},
			{Name: "beyond", Text: "λa:(num → real). λj:num. " +
				"    COND(j < m, z(j), COND(j = m, b, «reflected»(a)))"},
			{Name: "mixed", Text: "λa:(num → real). λn:num. λi:num. λk:num. " +
				"    (&1 - &1 / &n) * «bothAtA»(a, i, k) + &1 / &n * «beyond»(a, i, k)"},
			// How far the value of T with one tap at b exceeds the bound.
			{Name: "excess", Text: "p( " +
				"    site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), b))) - " +
				"p(site_group(field_ring(K), T, z)) - " +
				"(plane_width(Z ∪ {b}) - plane_width(Z)) * log(&q)"},
			// What the taps at b and 2b - a cost beyond T, with half the growth of the width.
			{Name: "spare", Text: "λa:(num → real). " +
				"    p(site_group(field_ring(K), «tapped»(2), «beyond»(a))) - " +
				"    p(site_group(field_ring(K), T, z)) + " +
				"    (plane_width(Z ∪ {«reflected»(a)}) - plane_width(Z ∪ {b})) * log(&q) / &2"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The first two taps of the walk from a to b in n steps, a the site of a leg of T that reads
		// g: they are the mixture at weight 1/n of two taps at a, which are free, and of taps at b
		// and at 2b - a.
		firstTwoTaps := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀m:num. " +
				"∀T:site_tensor(A, num). " +
				"∀z:(num → num → real). " +
				"∀b:(num → real). " +
				"∀g:((num → num → num) → num). " +
				"∀q:num. " +
				"∀a:(num → real). " +
				"∀n:num.",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
				"site_nonzero(field_ring(K), T)",
				"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
				"b ∈ vec_plane",
				"a ∈ vec_plane",
				"«reflected»(a) ∈ vec_plane",
				"site_explicit_taps(field_ring(K), m, T, z, g, {a})",
				"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
				"3 ≤ n",
			},
			Conclusion: "p(«alongPath»(a, n, 2)) ≤ " +
				"(&1 - &1 / &n) * p(site_group(field_ring(K), T, z)) + " +
				"&1 / &n * p(site_group(field_ring(K), «tapped»(2), «beyond»(a)))",
		}, func(
			d *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			m *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			z *Arrow2[Nat, Nat, Real],
			b *Arrow[Nat, Real],
			g *Arrow[Op[Nat], Nat],
			q *Expr[Nat],
			a *Arrow[Nat, Real],
			n *Expr[Nat],
			functional tensor_functional.TensorFunctionalFact[on.K],
			onT, nonzeroT, legsInPlane, tapInPlane, aPlane, reflectedPlane, readsA, below, three Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))
			fieldRing := d.TermAs[RingOps[A]]("field_ring(K)")
			twoTapLegs := d.TermAs[Set[Nat]]("{j:num | j < m + 2}")
			one := d.TermAs[Nat]("1")
			two := d.TermAs[Nat]("2")
			weight := d.TermAs[Real]("&1 / &n")
			oneTap := d.TermAs[SiteTensor[A, Nat]]("«tapped»(1)")
			twoTaps := d.TermAs[SiteTensor[A, Nat]]("«tapped»(2)")
			atA := d.TermAs[Fun2[Nat, Nat, Real]]("λj:num. COND(j < m, z(j), a)")
			bothAtA := d.TermAs[Fun2[Nat, Nat, Real]]("«bothAtA»(a)")
			beyond := d.TermAs[Fun2[Nat, Nat, Real]]("«beyond»(a)")
			mixed := d.TermAs[Fun2[Nat, Nat, Real]]("«mixed»(a, n)")
			gCut := d.TermAs[Fun[Op[Nat], Nat]]("λy:(num → num → num). g(label_cut(m, y))")
			freeAtA := d.Have(
				"one tap at a, where a leg of T reads g, is free",
				"p(site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), a))) = "+
					"p(site_group(field_ring(K), T, z))",
				By(
					functional,
					onT,
					nonzeroT,
					legsInPlane,
					below,
					readsA,
					At(ReadableTapFree, K, ν, p, m, q, T, z, g, a)))
			onTaps := d.Have(
				"T with one and with two taps are nonzero tensors on their legs",
				"site_tensor_on(field_ring(K), {j:num | j < m + 1}, «tapped»(1)) ∧ "+
					"site_nonzero(field_ring(K), «tapped»(1)) ∧ "+
					"site_tensor_on(field_ring(K), {j:num | j < m + 2}, «tapped»(2)) ∧ "+
					"site_nonzero(field_ring(K), «tapped»(2))",
				By(
					isField,
					below,
					nonzeroT,
					onT,
					At(tensor_family.TappedTensorOn, K, m, q, one, T, g),
					At(tensor_family.TappedTensorNonzero, K, m, q, one, T, g),
					At(tensor_family.TappedTensorOn, K, m, q, two, T, g),
					At(tensor_family.TappedTensorNonzero, K, m, q, two, T, g)))
			readOne := d.Have(
				"where T with one tap does not vanish, g at the cut choice lies below q",
				"∀y:(num → num → num). «tapped»(1).coeff(y) ≠ K.zero ⇒ g(label_cut(m, y)) < q",
				By(below))
			atAInPlane := d.Have(
				"T's legs and the tap at a stand in the plane",
				"∀j:num. j < m + 1 ⇒ COND(j < m, z(j), a) ∈ vec_plane",
				Derive(func(e *Argument) {
					e.FixAs[Nat]("j")
					e.Assume()
					e.Cases(e.TermAs[Bool]("j < m"))
					e.When(
						"a leg of T",
						func(f *Argument, before Fact) {
							f.Show(
								"z(j) is in the plane",
								By(legsInPlane, before))
						})
					e.Otherwise(
						"the tap at a",
						func(f *Argument, after Fact) {
							f.Show(
								"a is in the plane",
								By(after, aPlane))
						})
				}))
			secondStep := d.Have(
				"T with two taps is T with one tap and one more tap after it, of g at the cut choice",
				"«tapped»(2) = "+
					"site_tapped(field_ring(K), m + 1, q, 1, «tapped»(1), λy:(num → num → num). g(label_cut(m, y)))",
				By(At(tensor_family.SiteTappedStep, K, m, q, one, T, g)))
			tapReadsAtA := d.Have(
				"T with one tap has an explicit tap of g at a: its tap m, which stands there",
				"site_explicit_taps(field_ring(K), "+
					"    m + 1, "+
					"    «tapped»(1), "+
					"    λj:num. COND(j < m, z(j), a), "+
					"    λy:(num → num → num). g(label_cut(m, y)), "+
					"    {a})",
				Simp(Fwd(site_tensor.SiteExplicitTapsDef)),
				Derive(func(e *Argument) {
					e.FixAs[Fun[Nat, Real]]("c")
					atPoint := e.Assume()
					onPoint := e.Have(
						"c is a",
						"c = a",
						BySets(atPoint))
					e.Take(m)
					e.Show(
						"the tap m stands at a and carries the label of g "+
							"at the cut choice wherever the tensor is not zero",
						SplitConjAll(
							Case(
								"m is a leg of T with one tap",
								ByArith()),
							Case(
								"standing at a",
								ByArith(onPoint)),
							Case(
								"carrying the label of g at the cut choice",
								Derive(func(f *Argument) {
									f.FixAs[Fun2[Nat, Nat, Nat]]("y")
									nonzero := f.Assume()
									carries := f.Have(
										"where T with one tap is not zero, its one tap carries g at the cut choice",
										"«tapCondition»(1, y)",
										By(nonzero))
									tapParts := f.Conjuncts(
										carries,
										"the one tap carries g at the cut choice",
										"and the empty label lies past it")
									f.Show(
										"the one tap is the leg m",
										ByArith(tapParts[0].At(f.TermAs[Nat]("0"))))
								}))))
				}))
			secondFree := d.Have(
				"so a second tap at a is free as well",
				"p(site_group(field_ring(K), «tapped»(2), «bothAtA»(a))) = "+
					"p(site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), a)))",
				secondStep.Rw(),
				By(
					readOne,
					tapReadsAtA,
					onTaps,
					atAInPlane,
					functional,
					At(ReadableTapFree, K, ν, p, d.TermAs[Nat]("m + 1"), q, oneTap, atA, gCut, a)))
			mixable := d.Have(
				"both placements of the two taps stand in the plane, and 1/n is a weight",
				"(∀i:num. "+
					"    i ∈ {j:num | j < m + 2} ⇒ "+
					"    COND(i < m + 1, COND(i < m, z(i), a), a) ∈ vec_plane ∧ "+
					"    COND(i < m, z(i), COND(i = m, b, «reflected»(a))) ∈ vec_plane) ∧ "+
					"&0 ≤ &1 / &n ∧ "+
					"&1 / &n ≤ &1",
				SplitConjAll(
					Case(
						"T's legs at z, the taps at a, at b and at 2b - a",
						Derive(func(e *Argument) {
							e.FixAs[Nat]("i")
							e.Assume()
							e.Cases(e.TermAs[Bool]("i < m"))
							e.When(
								"a leg of T",
								func(f *Argument, before Fact) {
									f.Show(
										"z(i) is in the plane",
										ByArith(legsInPlane, before))
								})
							e.Otherwise(
								"a tap",
								func(f *Argument, after Fact) {
									f.Cases(f.TermAs[Bool]("i = m"))
									f.When(
										"the first tap at a or at b",
										func(h *Argument, first Fact) {
											h.Show(
												"a and b are in the plane",
												ByArith(after, first, tapInPlane, aPlane))
										})
									f.Otherwise(
										"the second tap at a or at 2b - a",
										func(h *Argument, second Fact) {
											h.Show(
												"a and 2b - a are in the plane",
												ByArith(after, second, reflectedPlane, aPlane))
										})
								})
						})),
					Case(
						"1/n is not negative",
						ByArith(three)),
					Case(
						"1/n is at most one",
						ByArith(three))))
			convex := d.Have(
				"the value is convex in the placement",
				"p(site_group(field_ring(K), «tapped»(2), «mixed»(a, n))) ≤ "+
					"(&1 - &1 / &n) * p(site_group(field_ring(K), «tapped»(2), «bothAtA»(a))) + "+
					"&1 / &n * p(site_group(field_ring(K), «tapped»(2), «beyond»(a)))",
				By(
					mixable,
					onTaps,
					functional,
					At(
						tensor_functional.TensorFunctionalConvexity,
						K,
						ν,
						p,
						twoTapLegs,
						twoTaps,
						bothAtA,
						beyond,
						weight)))
			agree := d.Have(
				"leg by leg the mixture is the placement of the first two points of the walk",
				"∀i:num. i ∈ {j:num | j < m + 2} ⇒ «mixed»(a, n, i) = COND(i < m, z(i), «point»(a, n, i - m + 1))",
				Derive(func(e *Argument) {
					e.FixAs[Nat]("i")
					leg := e.Assume()
					e.Cases(e.TermAs[Bool]("i < m"))
					e.When(
						"a leg of T stays at z(i)",
						func(f *Argument, before Fact) {
							f.Show(
								"both sides are z(i)",
								Funext(),
								ByArith(before))
						})
					e.Otherwise(
						"a tap",
						func(f *Argument, after Fact) {
							f.Cases(f.TermAs[Bool]("i = m"))
							f.When(
								"the first tap: 1/n of the way from a to b",
								func(h *Argument, first Fact) {
									h.Show(
										"the point 1 of the walk",
										Funext(),
										ByArith(after, three, first))
								})
							f.Otherwise(
								"the second tap: 1/n of the way from a to 2b - a",
								func(h *Argument, second Fact) {
									index := h.Have(
										"it is the leg m + 1, at the point 2 of the walk",
										"i - m + 1 = 2 ∧ ¬(i < m + 1)",
										ByArith(after, second, leg))
									h.Show(
										"the point 2 of the walk",
										Funext(),
										ByArith(after, second, three, index))
								})
						})
				}))
			twoTapsOutside := d.Have(
				"T with two taps carries the empty label alone past its legs",
				"∀i:num. i ∉ {j:num | j < m + 2} ⇒ «tapped»(2).labels(i) = {λk:num. 0}",
				By(onTaps, At(site_tensor.OnOutside, fieldRing, twoTapLegs, twoTaps)))
			regroup := d.Have(
				"so the mixture groups as the first two taps of the walk",
				"site_group(field_ring(K), «tapped»(2), «mixed»(a, n)) = «alongPath»(a, n, 2)",
				By(
					twoTapsOutside,
					agree,
					At(
						index_placement.GroupCongruence,
						fieldRing,
						twoTapLegs,
						twoTaps,
						mixed,
						d.TermAs[Fun2[Nat, Nat, Real]]("«walkSites»(a, n)"))))
			d.Show(
				"the two taps at a cost what T does",
				ByArith(freeAtA, secondFree, regroup, convex))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			m *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			z *Arrow2[Nat, Nat, Real],
			b *Arrow[Nat, Real],
			g *Arrow[Op[Nat], Nat],
			Z *Expr[Set[Fun[Nat, Real]]],
			q *Expr[Nat],
			functional tensor_functional.TensorFunctionalFact[on.K],
			onT, nonzeroT, legsInPlane, tapInPlane, taps, nonemptyZ, below Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			tapLegs := a.TermAs[Set[Nat]]("{j:num | j < m + 1}")
			zero := a.TermAs[Real]("&0")
			one := a.TermAs[Nat]("1")
			two := a.TermAs[Nat]("2")
			U := a.TermAs[SiteTensor[A, Nat]]("«tapped»(1)")
			readsZ := a.Unfolded(taps, site_tensor.SiteExplicitTapsDef)
			finiteZ := a.Have(
				"Z is finite, each of its points the site of one of the m legs of T",
				"finite(Z)",
				By(taps, site_tensor.SiteExplicitTapsFinite.At(fieldRing, m, T, z, g, Z)))
			onU := a.Have(
				"T with one tap of g is a tensor on the m + 1 legs",
				"site_tensor_on(field_ring(K), {j:num | j < m + 1}, «tapped»(1))",
				By(isField, onT, below, At(tensor_family.TappedTensorOn, K, m, q, one, T, g)))
			positive := a.Have(
				"T does not vanish at some choice, where g lies below q, so q is positive",
				"0 < q",
				Derive(func(b2 *Argument) {
					x, nonzeroAt := b2.UnpackAs[Op[Nat]](b2.Unfolded(nonzeroT, site_tensor.SiteNonzeroDef), "x")
					b2.Show(
						"g at that choice lies below q",
						ByArith(nonzeroAt, below.At(x)))
				}))
			logNonneg := a.Have(
				"so log q is not negative",
				"&0 ≤ log(&q)",
				ByArith(positive, At(real_exp_log.LogNonneg, a.TermAs[Real]("&q"))))
			start, inZ := a.UnpackAs[Fun[Nat, Real]](
				a.Have(
					"Z has a point a",
					"∃a:(num → real). a ∈ Z",
					BySets(nonemptyZ)),
				"a")
			legAtStart := a.Have(
				"T has an explicit tap of g at a, a point of Z",
				"site_explicit_taps(field_ring(K), m, T, z, g, {a})",
				Simp(Fwd(site_tensor.SiteExplicitTapsDef)),
				Derive(func(b2 *Argument) {
					point := b2.FixAs[Fun[Nat, Real]]("c")
					atPoint := b2.Assume()
					onPoint := b2.Have(
						"c is a",
						"c = a",
						BySets(atPoint))
					b2.Show(
						"a leg of T stands at a and reads g",
						By(onPoint, inZ, readsZ.At(point)))
				}))
			planeZ := a.Have(
				"Z lies in the plane, each of its points the site of a leg of T",
				"Z ⊆ vec_plane ∧ a ∈ vec_plane",
				BySets(readsZ, legsInPlane, inZ))
			vanish := a.Have(
				"a and b vanish from the index two on",
				"∀k:num. 2 ≤ k ⇒ a(k) = &0 ∧ b(k) = &0",
				By(tapInPlane, planeZ, At(vec_space.VecDef, zero, two, start), At(vec_space.VecDef, zero, two, b)))
			reflectedOrigin := a.TermAs[Fun[Nat, Real]]("«reflected»(a)")

			each := a.Have(
				"for every n ≥ 3, n times the excess of the tap is at most what the taps at b and 2b - a spare",
				"∀n:num. 3 ≤ n ⇒ &n * «excess» ≤ «spare»(a)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					three := c.Assume()
					weight := c.TermAs[Real]("&1 / &n")
					ends := c.Have(
						"the point n of the walk is b, and the point n + 1 is the mixture of b and 2b - a at weight 1/n",
						"«point»(a, n, n) = b ∧ "+
							"«point»(a, n, n + 1) = (λk:num. (&1 - &1 / &n) * b(k) + &1 / &n * (&2 * b(k) - a(k)))",
						Funext(),
						ByArith(three))
					vanishAll := c.Have(
						"2b - a and the points of the walk vanish from the index two on",
						"∀i k:num. 2 ≤ k ⇒ &2 * b(k) - a(k) = &0 ∧ «point»(a, n, i, k) = &0",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							k := d.FixAs[Nat]("k")
							far := d.Assume()
							d.Show(
								"a and b vanish there",
								ByArith(vanish.At(k), far))
						}))
					walkInPlane := c.Have(
						"so 2b - a and every point of the walk lie in the plane",
						"«reflected»(a) ∈ vec_plane ∧ (∀i:num. «point»(a, n, i) ∈ vec_plane)",
						SplitConj(
							Case(
								"2b - a is a vector of dimension 2",
								By(vanishAll.At(c.TermAs[Nat]("0")), At(vec_space.VecDef, zero, two, reflectedOrigin))),
							Case(
								"so is each point of the walk",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									d.Show(
										"it vanishes from the index two on",
										By(vanishAll.At(i), At(vec_space.VecDef, zero, two, d.TermAs[Fun[Nat, Real]]("«point»(a, n, i)"))))
								}))))
					sitesInPlane := c.Have(
						"the legs of the n taps stand in the plane, the first one at b or at its point of the walk",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < m + n"},
							Conclusion: "COND(j < m, z(j), «point»(a, n, j - m + 1)) ∈ vec_plane ∧ " +
								"COND(j = m, b, COND(j < m, z(j), «point»(a, n, j - m + 1))) ∈ vec_plane",
						},
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Assume()
							d.Cases(d.TermAs[Bool]("j < m"))
							d.When(
								"a leg of T stands at its site",
								func(e *Argument, before Fact) {
									e.Show(
										"z(j) is in the plane",
										ByArith(legsInPlane, before))
								})
							d.Otherwise(
								"a tap stands at b or at a point of the walk",
								func(e *Argument, after Fact) {
									e.Show(
										"both are in the plane",
										By(after, tapInPlane, walkInPlane))
								})
						}))
					lastIndex := c.Have(
						"the last tap is the leg m + n - 1, at the point n of the walk",
						"¬(m + n - 1 < m) ∧ m + n - 1 - m + 1 = n",
						ByArith(three))
					lastAtB := c.Have(
						"the last of the n taps stands at b",
						"COND(m + n - 1 < m, z(m + n - 1), «point»(a, n, m + n - 1 - m + 1)) = b",
						By(Normalized, lastIndex, ends))
					firstOntoLast := c.Have(
						"so the first tap moved onto the site of the last stands at b",
						"(λj:num. COND(j = m, «walkSites»(a, n, m + n - 1), «walkSites»(a, n, j))) = «firstAtB»(a, n)",
						Funext(),
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Show(
								"at m the site of the last tap, b, and the walk elsewhere",
								By(Normalized, lastAtB))
						}))
					counts := c.Have(
						"n is at least 1, as dropping the taps after the first asks, "+
							"and at least 2, as moving the first tap and bounding the walk do",
						"1 ≤ n ∧ 2 ≤ n",
						ByArith(three))

					legsOfU := c.Have(
						"T with one tap has its legs below m + 1, past them it carries the empty label alone",
						"∀i:num. i ∉ {j:num | j < m + 1} ⇒ «tapped»(1).labels(i) = {λk:num. 0}",
						By(onU, At(site_tensor.OnOutside, fieldRing, tapLegs, U)))
					atB := c.TermAs[Fun2[Nat, Nat, Real]]("λj:num. COND(j < m, z(j), b)")
					firstAtB := c.TermAs[Fun2[Nat, Nat, Real]](
						"«firstAtB»(a, n)")
					walkSites := c.TermAs[Fun2[Nat, Nat, Real]]("«walkSites»(a, n)")
					sameOnLegs := c.Have(
						"on the legs of T with one tap the two placements agree",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {j:num | j < m + 1}"},
							Conclusion: "COND(i < m, z(i), b) = COND(i = m, b, COND(i < m, z(i), «point»(a, n, i - m + 1)))",
						},
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							leg := d.Assume()
							d.Cases(d.TermAs[Bool]("i < m"))
							d.When(
								"a leg of T stands at z(i)",
								func(e *Argument, before Fact) {
									e.Show(
										"z(i) on both sides",
										ByArith(before))
								})
							d.Otherwise(
								"the tap stands at b",
								func(e *Argument, after Fact) {
									e.Show(
										"b on both sides",
										ByArith(after, leg))
								})
						}))
					regroupU := c.Have(
						"T with one tap groups alike with its tap at b and with "+
							"the taps of the walk after it, which it does not have",
						"site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), b)) = "+
							"site_group(field_ring(K), «tapped»(1), «firstAtB»(a, n))",
						By(legsOfU, sameOnLegs, At(index_placement.GroupCongruence, fieldRing, tapLegs, U, atB, firstAtB)))
					movedOntoLast := c.Have(
						"the first tap moved onto the last does not raise it",
						"p(site_group(field_ring(K), «tapped»(n), «firstAtB»(a, n))) ≤ p(«alongPath»(a, n, n))",
						By(
							firstOntoLast,
							functional,
							onT,
							nonzeroT,
							below,
							sitesInPlane,
							counts,
							At(TapMovedOntoLast, K, ν, p, m, q, n, T, g, walkSites)))
					moreTaps := c.Have(
						"the taps after the first do not lower the value",
						"p(site_group(field_ring(K), «tapped»(1), «firstAtB»(a, n))) ≤ "+
							"p(site_group(field_ring(K), «tapped»(n), «firstAtB»(a, n)))",
						By(
							functional,
							onT,
							nonzeroT,
							below,
							sitesInPlane,
							counts,
							At(TapsMonotone, K, ν, p, m, q, one, n, T, g, firstAtB)))
					dropped := c.Have(
						"so T with one tap is valued at most as the n taps of the walk",
						"p(site_group(field_ring(K), «tapped»(1), «firstAtB»(a, n))) ≤ p(«alongPath»(a, n, n))",
						ByArith(moreTaps, movedOntoLast))
					ray := c.Have(
						"the n taps of the walk cost at most the first two and half the growth of the widths",
						"p(«alongPath»(a, n, n)) ≤ "+
							"p(«alongPath»(a, n, 2)) + "+
							"(«widthWith»(a, n, n + 1) + "+
							"    «widthWith»(a, n, n) - "+
							"    «widthWith»(a, n, 3) - "+
							"    «widthWith»(a, n, 2)) / "+
							"&2 * "+
							"log(&q)",
						By(
							taps,
							below,
							legsInPlane,
							inZ,
							tapInPlane,
							nonzeroT,
							counts,
							onT,
							functional,
							At(TapWalkBound, K, ν, p, m, q, n, n, T, z, g, Z, start, b)))

					firstTwo := c.Have(
						"the first two taps are the mixture at weight 1/n of two "+
							"taps at a, which are free, and of taps at b and 2b - a",
						"p(«alongPath»(a, n, 2)) ≤ "+
							"(&1 - &1 / &n) * p(site_group(field_ring(K), T, z)) + "+
							"&1 / &n * p(site_group(field_ring(K), «tapped»(2), «beyond»(a)))",
						By(
							functional,
							onT,
							nonzeroT,
							legsInPlane,
							tapInPlane,
							planeZ,
							walkInPlane,
							legAtStart,
							below,
							three,
							At(firstTwoTaps, K, ν, p, m, T, z, b, g, q, start, n)))
					weights := c.Have(
						"1/n is a weight, n being positive",
						"&0 ≤ &1 / &n ∧ &1 / &n ≤ &1 ∧ &0 < &n",
						ByArith(three))
					overshoot := c.Have(
						"the point n + 1, the mixture of b and 2b - a, adds at most that mixture of their widths",
						"«widthWith»(a, n, n + 1) ≤ "+
							"(&1 - &1 / &n) * plane_width(Z ∪ {b}) + &1 / &n * plane_width(Z ∪ {«reflected»(a)})",
						By(finiteZ, ends, weights, At(tensor_mean_width.WidthConvexPoint, Z, b, reflectedOrigin, weight)))
					withPoints := c.Have(
						"Z with either point is finite and holds Z",
						"finite(Z ∪ {«point»(a, n, 2)}) ∧ "+
							"finite(Z ∪ {«point»(a, n, 3)}) ∧ "+
							"Z ⊆ Z ∪ {«point»(a, n, 2)} ∧ "+
							"Z ⊆ Z ∪ {«point»(a, n, 3)}",
						BySets(finiteZ, finite_set.FiniteUnion, finite_set.FiniteSing))
					widths := c.Have(
						"the points 2 and 3 do not shrink the width of Z, and the point n is b",
						"plane_width(Z) ≤ «widthWith»(a, n, 2) ∧ "+
							"plane_width(Z) ≤ «widthWith»(a, n, 3) ∧ "+
							"«widthWith»(a, n, n) = plane_width(Z ∪ {b})",
						By(
							nonemptyZ,
							ends,
							withPoints,
							At(
								tensor_mean_width.PlaneWidthMonotone, Z, c.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {«point»(a, n, 2)}")),
							At(
								tensor_mean_width.PlaneWidthMonotone, Z, c.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {«point»(a, n, 3)}"))))
					logQ := c.TermAs[Real]("log(&q)")
					widthZ := c.TermAs[Real]("plane_width(Z)")
					unscaled := c.Have(
						"so the excess of the tap is at most 1/n of what the taps at b and 2b - a spare",
						"«excess» ≤ &1 / &n * «spare»(a)",
						ByArith(
							regroupU,
							dropped,
							ray,
							firstTwo,
							overshoot,
							logNonneg,
							widths,
							weights,
							real_order_ring.LessEqMulRight.At(
								c.TermAs[Real]("«widthWith»(a, n, n + 1)"),
								c.TermAs[Real](
									"(&1 - &1 / &n) * plane_width(Z ∪ {b}) + &1 / &n * plane_width(Z ∪ {«reflected»(a)})"),
								logQ),
							real_order_ring.LessEqMulRight.At(widthZ, c.TermAs[Real]("«widthWith»(a, n, 2)"), logQ),
							real_order_ring.LessEqMulRight.At(widthZ, c.TermAs[Real]("«widthWith»(a, n, 3)"), logQ)))
					c.Show(
						"n times it is at most what they spare",
						ByArith(
							unscaled,
							weights,
							real_order_ring.LessEqMulLeft.At(
								c.TermAs[Real]("&n"),
								c.TermAs[Real]("«excess»"),
								c.TermAs[Real]("&1 / &n * «spare»(a)"))))
				}))
			shifted := a.Have(
				"from n + 2 ≥ 3, n times the excess is at most what is spared less twice the excess",
				"∀n:num. 1 ≤ n ⇒ &n * «excess» ≤ «spare»(a) - &2 * «excess»",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("n")
					one := c.Assume()
					c.Show(
						"the bound at n + 2",
						ByArith(each.At(c.TermAs[Nat]("n + 2")), one))
				}))
			a.Show(
				"bounded multiples of the excess leave it not positive",
				ByArith(
					shifted,
					At(
						real_archimedean.NonposOfBoundedMultiples,
						a.TermAs[Real]("«excess»"),
						a.TermAs[Real]("«spare»(a) - &2 * «excess»"))))
		})
	}),
})}
