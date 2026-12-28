// padded_bound.go — one more tap at a point between a point of Z and a point x of the plane:
// bounded by convexity of the functional in the placement of the padded tensor.

package tensor_tap

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PaddedTapBound — let T have explicit taps of g at the sites of Z. One more tap of g at
// b = t·x + (1 − t)·a, for points a and e of Z with b − a = (1 − t)(a − e), raises the value of T by
// at most t times the growth of the width from Z to Z with x, times log q. The padded tensor, T
// beside a one-time pad, placed with its tap at b and its pads moved by b − a is, leg by leg, the mix
// at the weight t of its placement with the tap at a and the pads moved by a − e and its placement
// with the tap at x and the pads at their own sites: on the pads z + (b − a) = (1 − t)(z + (a − e)) +
// t·z. The functional is convex in the placement (tensor_functional.TensorFunctionalConvexity), and
// the three placed values are those of T with one tap at b, of T, and of T with the width of Z with
// x, each plus the width of Z times log q, which cancels.
var PaddedTapBound = paddedTapBoundThm{family.Add(registry.ProofEntry{
	Name: "PaddedTapBound",
	Key:  "prop_fcb3529d0e436c76",
	Reading: "With explicit taps of g at the sites of Z, one more tap of g at b = t·x + " +
		"(1 - t)·a, for points a and e of Z with b - a = (1 - t)(a - e), raises the value " +
		"of T by at most t times the increase of the width from Z to Z with x, times log q.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀a e x b:(num → real). " +
			"∀t:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"site_explicit_taps(field_ring(K), m, T, z, g, Z)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"a ∈ Z",
			"e ∈ Z",
			"x ∈ vec_plane",
			"&0 ≤ t",
			"t ≤ &1",
			"∀k:num. b(k) = t * x(k) + (&1 - t) * a(k)",
			"∀k:num. b(k) - a(k) = (&1 - t) * (a(k) - e(k))",
		},
		Conclusion: "p(site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), b))) ≤ " +
			"p(site_group(field_ring(K), T, z)) + t * (plane_width(Z ∪ {x}) - plane_width(Z)) * log(&q)",
		Abbrev: Abbrev{
			// The padded tensor's legs placed with the tap at x and the pads at their own sites.
			{Name: "tapAtX", Text: "λj:num. COND(j < m, z(j), COND(j = m, x, z(j - (m + 1))))"},
			// The tap at a and the pads moved by a − e.
			{Name: "tapAtA", Text: "λj:num. " +
				"    COND(j < m, z(j), COND(j = m, a, λk:num. z(j - (m + 1), k) + (a(k) - e(k))))"},
			// The tap at b and the pads moved by b − a.
			{Name: "tapAtB", Text: "λj:num. " +
				"    COND(j < m, z(j), COND(j = m, b, λk:num. z(j - (m + 1), k) + b(k) - a(k)))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, q *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Op[Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		a, e, x, b *Arrow[Nat, Real],
		t *Expr[Real],
		functional, onT, nonzero, sites, taps, below, aInZ, eInZ, xPlane, tLower, tUpper, bMix, bStep Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		fieldRing := arg.TermAs[RingOps[A]]("field_ring(K)")
		zero := arg.TermAs[Real]("&0")
		two := arg.TermAs[Nat]("2")
		gap := arg.TermAs[Fun[Nat, Real]]("λk:num. a(k) - e(k)")
		inPlane := arg.Have(
			"each point of Z is the site of a leg of T, so it lies in the plane",
			"∀c:(num → real). c ∈ Z ⇒ c ∈ vec_plane",
			BySets(
				taps,
				sites,
				site_tensor.SiteExplicitTapsWithin.At(
					fieldRing,
					m,
					T,
					z,
					g,
					Z,
					arg.TermAs[Set[Fun[Nat, Real]]]("vec_plane"))))
		gapPlane := arg.Have(
			"a − e lies in the plane",
			"(λk:num. a(k) - e(k)) ∈ vec_plane",
			Derive(func(d *Argument) {
				vanishes := d.Have(
					"from the index two on a and e vanish, and so does a − e",
					"∀k:num. 2 ≤ k ⇒ a(k) - e(k) = &0",
					ByArith(
						aInZ,
						eInZ,
						inPlane.At(a),
						inPlane.At(e),
						At(vec_space.VecDef, zero, two, a),
						At(vec_space.VecDef, zero, two, e)))
				d.Show(
					"so it is a vector of dimension 2",
					By(vanishes, vec_space.VecDef))
			}))
		bPlane := arg.Have(
			"b = t·x + (1 − t)·a lies in the plane, a sum of multiples of two of its points",
			"b ∈ vec_plane",
			By(
				bMix,
				xPlane,
				aInZ,
				inPlane.At(a),
				At(
					euclidean.PlaneAdd,
					arg.TermAs[Fun[Nat, Real]]("λk:num. t * x(k)"),
					arg.TermAs[Fun[Nat, Real]]("λk:num. (&1 - t) * a(k)")),
				euclidean.PlaneScale.At(t, x),
				euclidean.PlaneScale.At(arg.TermAs[Real]("&1 - t"), a)))
		backToE := arg.Have(
			"a less the pads' move a − e, which the placement with the tap at a asks in Z, is e",
			"(λk:num. a(k) - (a(k) - e(k))) ∈ Z",
			Derive(func(d *Argument) {
				back := d.Have(
					"a − (a − e) = e",
					"(λk:num. a(k) - (a(k) - e(k))) = e",
					Funext(),
					ByArith())
				d.Show(
					"e lies in Z",
					By(back, eInZ))
			}))
		legsInPlane := arg.Have(
			"both placements put every leg of the padded tensor in the plane",
			"∀i:num. i ∈ {j:num | j < m + 1 + m} ⇒ «tapAtA»(i) ∈ vec_plane ∧ «tapAtX»(i) ∈ vec_plane",
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				leg := d.Assume()
				d.Cases(d.TermAs[Bool]("i < m"))
				d.When(
					"a leg of T stands at z(i) in both",
					func(c *Argument, before Fact) {
						c.Show(
							"a site of T",
							By(before, sites.At(i)))
					})
				d.Otherwise(
					"past T's legs",
					func(c *Argument, past Fact) {
						c.Cases(Equal(i, m))
						c.When(
							"the tap stands at a in one and at x in the other",
							func(h *Argument, atM Fact) {
								h.Show(
									"a lies in Z and x in the plane",
									ByArith(atM, aInZ, inPlane.At(a), xPlane))
							})
						c.Otherwise(
							"a pad stands at its site moved by a − e in one and at its site in the other",
							func(h *Argument, notM Fact) {
								site := h.TermAs[Nat]("i - (m + 1)")
								siteOf := h.TermAs[Fun[Nat, Real]]("z(i - (m + 1))")
								h.Show(
									"its site is the site of a leg of T, and a − e lies in the plane",
									ByArith(past, notM, leg, sites.At(site), gapPlane, At(euclidean.PlaneAdd, siteOf, gap)))
							})
					})
			}))
		mixed := arg.Have(
			"leg by leg the tap at b with the pads moved by b − a "+
				"is the mix at the weight t of the other two placements",
			"«tapAtB» = (λi:num. λk:num. (&1 - t) * «tapAtA»(i, k) + t * «tapAtX»(i, k))",
			Funext(),
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				k := d.FixAs[Nat]("k")
				d.Cases(d.TermAs[Bool]("i < m"))
				d.When(
					"a leg of T stays at its site",
					func(c *Argument, before Fact) {
						c.Show(
							"z(i) in all three",
							ByArith(before))
					})
				d.Otherwise(
					"past T's legs",
					func(c *Argument, past Fact) {
						c.Cases(Equal(i, m))
						c.When(
							"the tap: b = t·x + (1 − t)·a",
							func(h *Argument, atM Fact) {
								h.Show(
									"b mixes x and a",
									ByArith(atM, bMix.At(k)))
							})
						c.Otherwise(
							"a pad: b − a = (1 − t)·(a − e)",
							func(h *Argument, notM Fact) {
								h.Show(
									"its site moved by b − a mixes its site moved by a − e and its site",
									ByArith(past, notM, bStep.At(k)))
							})
					})
			}))
		convex := arg.Have(
			"the functional at the padded tensor is convex in the placement",
			"p(site_group(field_ring(K), «padded», «tapAtB»)) ≤ "+
				"(&1 - t) * p(site_group(field_ring(K), «padded», «tapAtA»)) + "+
				"t * p(site_group(field_ring(K), «padded», «tapAtX»))",
			By(
				mixed,
				functional,
				isField,
				onT,
				nonzero,
				below,
				At(PaddedTensorOn, K, m, q, T, z, g, Z),
				At(PaddedNonzero, K, m, q, T, z, g, Z),
				legsInPlane,
				tLower,
				tUpper,
				tensor_functional.TensorFunctionalConvexity.At(
					K,
					ν,
					p,
					arg.TermAs[Set[Nat]]("{j:num | j < m + 1 + m}"),
					arg.TermAs[SiteTensor[A, Nat]]("«padded»"),
					arg.TermAs[Fun2[Nat, Nat, Real]]("«tapAtA»"),
					arg.TermAs[Fun2[Nat, Nat, Real]]("«tapAtX»"),
					t)))
		atB := arg.Have(
			"with the tap at b and the pads moved by b − a, the padded tensor "+
				"has the value of T with one tap at b plus the width of Z times log q",
			"p(site_group(field_ring(K), «padded», «tapAtB»)) = "+
				"p(site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), b))) + "+
				"plane_width(Z) * log(&q)",
			By(
				functional,
				onT,
				nonzero,
				sites,
				taps,
				below,
				aInZ,
				bPlane,
				At(PaddedPlacementTap, K, ν, p, m, q, T, z, g, Z, a, b)))
		atA := arg.Have(
			"with the tap at a and the pads moved by a − e, it has T's value plus the width of Z times log q",
			"p(site_group(field_ring(K), «padded», «tapAtA»)) = "+
				"p(site_group(field_ring(K), T, z)) + plane_width(Z) * log(&q)",
			By(
				functional,
				onT,
				nonzero,
				sites,
				taps,
				below,
				aInZ,
				backToE,
				gapPlane,
				At(PaddedPlacementShift, K, ν, p, m, q, T, z, g, Z, a, gap)))
		atX := arg.Have(
			"with the tap at x and the pads at their sites, it "+
				"has T's value plus the width of Z with x times log q",
			"p(site_group(field_ring(K), «padded», «tapAtX»)) = "+
				"p(site_group(field_ring(K), T, z)) + plane_width(Z ∪ {x}) * log(&q)",
			By(
				functional,
				onT,
				nonzero,
				sites,
				taps,
				below,
				xPlane,
				At(PaddedPlacementWidth, K, ν, p, m, q, T, z, g, Z, x)))
		arg.Show(
			"in the convexity bound the width of Z times log q cancels",
			ByArith(convex, atB, atA, atX))
	}),
})}
