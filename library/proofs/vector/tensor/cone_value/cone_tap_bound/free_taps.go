// free_taps.go — a tap copied downwards across its value's sector costs nothing.
//
// Any value of a context tapped far enough down the vertical axis costs nothing, in the context and
// in every extension of it.

package cone_tap_bound

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTapCopyFree — a value of type I tapped at a site a is tapped again, at no cost, at any site b
// no higher than a at every slope of I. The difference b − a has temperature at most zero across
// I, so at every slope of I the greatest temperature of a and b is a's: the width in I of the taps
// does not grow, so the entropy bound (ConeTapBound) does not let the tap raise the cone value, and
// no tap lowers it (cone_tap.ConeTapMonotone).
var ConeTapCopyFree = coneTapCopyFreeThm{family.Add(registry.ProofEntry{
	Name: "ConeTapCopyFree",
	Key:  "prop_e93e9f2df744584b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"fst(I) < snd(I)",
			"cone_type(C, I, f)",
			"cone_explicit_tap(K, C, f, a)",
			"(λk:num. b(k) - a(k)) ∈ sector_rear_cone(I)",
		},
		Conclusion: "cone_value(K, p, cone_tap(K, C, f, b)) = cone_value(K, p, C)",
		Abbrev: Abbrev{
			// The temperature of a at the slope s.
			{Name: "temperature", Text: "λs:real. ⟪a, slope_direction(s)⟫_2"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		a, b *Arrow[Nat, Real],
		functional, context, sector, typed, tapped, below Fact,
	) {
		j, leg := arg.UnpackAs[Nat](arg.Unfolded(tapped, cone_tap.ConeExplicitTapDef), "j")
		legParts := arg.Conjuncts(
			leg,
			"the leg j is a leg of C",
			"it stands at a",
			"it carries the label of f")
		aInPlane := arg.Have(
			"a is the site of a leg of C, so it lies in the plane",
			"a ∈ vec_plane",
			By(Normalized, legParts[0], legParts[1], At(cone_context.ConeLegsInPlane.Read(context), j)))
		rear := arg.Conjuncts(
			arg.Unfolded(below, plane_sector.SectorRearConeDef),
			"b − a lies in the plane",
			"its temperatures in the sector are at most zero")
		difference := arg.TermAs[Fun[Nat, Real]]("λk:num. b(k) - a(k)")
		back := arg.Have(
			"b is a moved by b − a",
			"(λk:num. a(k) + (b(k) - a(k))) = b",
			Funext(),
			ByArith())
		bInPlane := arg.Have(
			"so b lies in the plane",
			"b ∈ vec_plane",
			By(back, aInPlane, rear[0], At(euclidean.PlaneAdd, a, difference)))

		pair := arg.TermAs[Set[Fun[Nat, Real]]]("{a} ∪ {b}")
		single := arg.TermAs[Set[Fun[Nat, Real]]]("{a}")
		sets := arg.Have(
			"{a} and {a} ∪ {b} are finite and hold a",
			"finite({a}) ∧ finite({a} ∪ {b}) ∧ a ∈ {a} ∧ a ∈ {a} ∪ {b} ∧ {a} ≠ ∅ ∧ {a} ∪ {b} ≠ ∅",
			BySets(
				finite_set.FiniteSing.At(a),
				finite_set.FiniteSing.At(b),
				finite_set.FiniteUnion.At(single, arg.TermAs[Set[Fun[Nat, Real]]]("{b}"))))
		supports := arg.Have(
			"at every slope of I the greatest temperature of {a} ∪ {b} is a's",
			Statement{
				Binders:    "∀s:real.",
				Hypotheses: []string{"fst(I) ≤ s ∧ s ≤ snd(I)"},
				Conclusion: "plane_support({a} ∪ {b}, slope_direction(s)) = plane_support({a}, slope_direction(s))",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[Real]("s")
				slope := c.Assume()
				direction := c.TermAs[Fun[Nat, Real]]("slope_direction(s)")
				lower := c.Have(
					"at the slope s the temperature of b is at most that of a",
					"⟪b, slope_direction(s)⟫_2 ≤ «temperature»(s)",
					ByArith(
						rear[1].At(s),
						slope,
						finite_polyhedra.PlaneDotCoordinates.At(a, direction),
						finite_polyhedra.PlaneDotCoordinates.At(b, direction),
						finite_polyhedra.PlaneDotCoordinates.At(difference, direction)))
				both := c.Have(
					"so no point of {a} ∪ {b} has a greater temperature than a",
					"∀v:(num → real). v ∈ {a} ∪ {b} ⇒ ⟪v, slope_direction(s)⟫_2 ≤ «temperature»(s)",
					Derive(func(e *Argument) {
						e.FixAs[Fun[Nat, Real]]("v")
						in := e.Assume()
						which := e.Have(
							"v is a or b",
							"v = a ∨ v = b",
							BySets(in))
						e.Show(
							"a has its own temperature, and that of b is at most it",
							By(lower, which, real_order_ring.LessEqRefl))
					}))
				alone := c.Have(
					"nor is the point of {a}",
					"∀v:(num → real). v ∈ {a} ⇒ ⟪v, slope_direction(s)⟫_2 ≤ «temperature»(s)",
					BySets(both))
				temperature := c.TermAs[Real]("«temperature»(s)")
				c.Show(
					"both supports are the temperature of a, which lies in both sets",
					ByArith(
						both,
						alone,
						sets,
						finite_polyhedra.PointBelowSupport.At(single, a, direction),
						finite_polyhedra.PointBelowSupport.At(pair, a, direction),
						finite_polyhedra.SupportLeastBound.At(single, direction, temperature),
						finite_polyhedra.SupportLeastBound.At(pair, direction, temperature)))
			}))
		between := arg.Have(
			"so the two supports agree at every slope between the ends of I",
			Statement{
				Binders:    "∀s:real.",
				Hypotheses: []string{"min(fst(I), snd(I)) ≤ s ∧ s ≤ max(fst(I), snd(I))"},
				Conclusion: "plane_support({a} ∪ {b}, slope_direction(s)) = plane_support({a}, slope_direction(s))",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[Real]("s")
				inside := c.Assume()
				c.Show(
					"I runs from fst(I) to snd(I)",
					ByArith(supports.At(s), sector, inside))
			}))
		sameWidth := arg.Have(
			"so the width of the taps in I does not grow",
			"sector_width(I, {a} ∪ {b}) = sector_width(I, {a})",
			By(between, plane_sector.SectorWidthCongruence.At(I, pair, single)))
		tapSet := arg.Have(
			"the explicit tap at a is a finite nonempty set of them",
			"finite({a}) ∧ {a} ≠ ∅ ∧ (∀z:(num → real). z ∈ {a} ⇒ cone_explicit_tap(K, C, f, z))",
			BySets(tapped, finite_set.FiniteSing.At(a)))
		arg.Show(
			"so the entropy bound keeps the cone value from rising, and the tap does not lower it",
			ByArith(
				sameWidth,
				sector,
				bInPlane,
				tapSet,
				context,
				typed,
				functional,
				ConeTapBound.At(K, ν, p, C, I, f, single, b),
				cone_tap.ConeTapMonotone.At(K, ν, p, C, f, b)))
	}),
})}

// ConeReadTapFree — a value read off taps that all stand above a site d across a sector I costs
// nothing tapped at d: the legs w(j), j in a finite set J, carry at each assignment x the one label
// h(j, x) among finitely many, a label depending only on the variables whose sectors lie within I,
// the point d lies in the rear cone of I from each of them, and f is a function of those labels.
// The claim is proved with legs standing at d itself read beside the taps, by induction on J. With
// no tap above d, f reads the legs at d alone (ConeSiteReadTapFree). One more tap q is numbered by a
// code c of the labels h(q, ·) it reads (finite_set.FiniteValueCode): tapping c at the site of w(q)
// is free, c reading the one leg there (ConeSiteReadTapFree), and so is moving that tap down to d, c
// being of type I (ConeTapCopyFree); f then reads the other taps and the legs at d, the new one among
// them, and the claim for the other taps applies. The taps of c commute past the tap of f (cone_tap.ConeTapsCommute) and
// taps do not lower the value (cone_tap.ConeTapMonotone), so tapping f costs nothing.
var ConeReadTapFree = coneReadTapFreeThm{family.Add(registry.ProofEntry{
	Name: "ConeReadTapFree",
	Key:  "prop_2b5f70c196a1f799",
	Reading: "A value read off taps standing above a site " +
		"across a sector is tapped at that site at no cost.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀E:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀J:set(num). " +
			"∀w:(num → num). " +
			"∀h:(num → (num → num) → num → num). " +
			"∀f:((num → num) → num). " +
			"∀d:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, E)",
			"fst(I) < snd(I)",
			"d ∈ vec_plane",
			"finite(J)",
			"∀j:num. j ∈ J ⇒ w(j) < E.legs ∧ (λk:num. d(k) - E.site(w(j), k)) ∈ sector_rear_cone(I)",
			"∀j:num. ∀x:(num → num). ∀y:(num → num → num). " +
				"    j ∈ J ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(w(j)) = h(j, x)",
			"∀j:num. ∀x:(num → num). j ∈ J ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(w(j)))",
			"∀j:num. ∀x y:(num → num). " +
				"    j ∈ J ∧ " +
				"    x ∈ cone_assignments(E) ∧ " +
				"    y ∈ cone_assignments(E) ∧ " +
				"    (∀i:num. i < E.arity ∧ sector_within(E.sector(i), I) ⇒ x(i) = y(i)) ⇒ " +
				"    h(j, x) = h(j, y)",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ (∀j:num. j ∈ J ⇒ h(j, x) = h(j, y)) ⇒ " +
				"    f(x) = f(y)",
		},
		Conclusion: "cone_value(K, p, cone_tap(K, E, f, d)) = cone_value(K, p, E)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A value read off one leg costs nothing tapped at that leg's site: read as a family of one,
			// the leg is the case of one leg of a tap read at one site.
			oneLegFree := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀E:cone_context(A). " +
					"∀l:num. " +
					"∀H:((num → num) → num → num). " +
					"∀c:((num → num) → num).",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"cone_context_on(K, ν, E)",
					"l < E.legs",
					"∀x:(num → num). ∀y:(num → num → num). " +
						"    x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(l) = H(x)",
					"∀x:(num → num). x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(l))",
					"∀x y:(num → num). x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ H(x) = H(y) ⇒ c(x) = c(y)",
				},
				Conclusion: "cone_value(K, p, cone_tap(K, E, c, E.site(l))) = cone_value(K, p, E)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					E *Expr[ConeContext[A]],
					l *Expr[Nat],
					H *Expr[Fun2[Fun[Nat, Nat], Nat, Nat]],
					c *Arrow[Fun[Nat, Nat], Nat],
					functional, context, isLeg, reads, finitely, determined Fact,
				) {
					siteInPlane := a.Have(
						"the leg stands at a site of the plane",
						"E.site(l) ∈ vec_plane",
						By(cone_context.ConeLegsInPlane.Read(context), isLeg))
					oneLegInjective := a.Have(
						"the one leg is a one-to-one family of legs",
						"injective_on({i:num | i < 1}, λi:num. l)",
						ByArith(functions.InjectiveOnDef))
					oneLeg := a.Have(
						"read as a family of one, the leg stands at its site and reads H among finitely many labels",
						"(∀i:num. i < 1 ⇒ l < E.legs ∧ E.site(l) = E.site(l)) ∧ "+
							"(∀i:num. ∀x:(num → num). ∀y:(num → num → num). "+
							"    i < 1 ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(l) = H(x)) ∧ "+
							"(∀i:num. ∀x:(num → num). i < 1 ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(l)))",
						By(isLeg, reads, finitely))
					readsOneLeg := a.Have(
						"c reads the one label of that leg",
						Statement{
							Binders: "∀x y:(num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
								"y ∈ cone_assignments(E)",
								"∀i:num. i < 1 ⇒ H(x) = H(y)",
							},
							Conclusion: "c(x) = c(y)",
						},
						Derive(func(r *Argument) {
							x := r.FixAs[Fun[Nat, Nat]]("x")
							y := r.FixAs[Fun[Nat, Nat]]("y")
							agree := r.Conjuncts(
								r.Assume(),
								"x is an assignment",
								"so is y",
								"and the leg reads one label at both")
							inX, inY, sameLabels := agree[0], agree[1], agree[2]
							r.Show(
								"so c takes one value at both",
								By(inX, inY, sameLabels.At(r.TermAs[Nat]("0")), determined.At(x, y)))
						}))
					a.Show(
						"so the tap of c at the site of the leg is a tap read off legs at one site",
						By(
							oneLegInjective,
							siteInPlane,
							oneLeg,
							readsOneLeg,
							context,
							functional,
							At(
								ConeSiteReadTapFree,
								K,
								ν,
								p,
								E,
								a.TermAs[Nat]("1"),
								a.TermAs[Fun[Nat, Nat]]("λi:num. l"),
								a.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("λi:num. λx:(num → num). H(x)"),
								c,
								a.TermAs[Fun[Nat, Real]]("E.site(l)"))))
				})
			// Two further taps of a code c of the label the tap q reads keep the hypotheses of the claim:
			// E₁ is E with c tapped at the site of w(q) and E₂ is E₁ with c tapped at d. In E₂ the taps of
			// S still stand above d and read h, and the leg of the second tap stands at d beside the legs
			// ρ and reads c, which tells the label of the tap q; so f is read off the taps of S and the
			// legs at d.
			twoTapsKeep := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀I:prod(real, real). " +
					"∀d:(num → real). " +
					"∀S:set(num). " +
					"∀q:num. " +
					"∀E E₁ E₂:cone_context(A). " +
					"∀w:(num → num). " +
					"∀h:(num → (num → num) → num → num). " +
					"∀f:((num → num) → num). " +
					"∀n:num. " +
					"∀ρ:(num → num). " +
					"∀v:(num → (num → num) → num → num). " +
					"∀c:((num → num) → num).",
				Hypotheses: []string{
					"field_on(K)",
					"d ∈ vec_plane",
					"cone_context_on(K, ν, E)",
					"E₁ = cone_tap(K, E, c, E.site(w(q)))",
					"E₂ = cone_tap(K, E₁, c, d)",
					"∀j:num. j ∈ insert(q, S) ⇒ w(j) < E.legs ∧ (λk:num. d(k) - E.site(w(j), k)) ∈ sector_rear_cone(I)",
					"∀j:num. ∀x:(num → num). ∀y:(num → num → num). " +
						"    j ∈ insert(q, S) ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(w(j)) = h(j, x)",
					"∀j:num. ∀x:(num → num). " +
						"    j ∈ insert(q, S) ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(w(j)))",
					"∀j:num. ∀x y:(num → num). " +
						"    j ∈ insert(q, S) ∧ " +
						"    x ∈ cone_assignments(E) ∧ " +
						"    y ∈ cone_assignments(E) ∧ " +
						"    (∀i:num. i < E.arity ∧ sector_within(E.sector(i), I) ⇒ x(i) = y(i)) ⇒ " +
						"    h(j, x) = h(j, y)",
					"injective_on({i:num | i < n}, ρ)",
					"∀i:num. i < n ⇒ ρ(i) < E.legs ∧ E.site(ρ(i)) = d",
					"∀i:num. ∀x:(num → num). ∀y:(num → num → num). " +
						"    i < n ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(ρ(i)) = v(i, x)",
					"∀i:num. ∀x:(num → num). i < n ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(ρ(i)))",
					"∀x y:(num → num). " +
						"    x ∈ cone_assignments(E) ∧ " +
						"    y ∈ cone_assignments(E) ∧ " +
						"    (∀j:num. j ∈ insert(q, S) ⇒ h(j, x) = h(j, y)) ∧ " +
						"    (∀i:num. i < n ⇒ v(i, x) = v(i, y)) ⇒ " +
						"    f(x) = f(y)",
					"∀x y:(num → num). " +
						"    x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ c(x) = c(y) ⇒ h(q, x) = h(q, y)",
				},
				Conclusion: "cone_context_on(K, ν, E₂) ∧ " +
					"(∀j:num. j ∈ S ⇒ w(j) < E₂.legs ∧ (λk:num. d(k) - E₂.site(w(j), k)) ∈ sector_rear_cone(I)) ∧ " +
					"(∀j:num. ∀x:(num → num). ∀y:(num → num → num). " +
					"    j ∈ S ∧ x ∈ cone_assignments(E₂) ∧ E₂.body(x).coeff(y) ≠ K.zero ⇒ y(w(j)) = h(j, x)) ∧ " +
					"(∀j:num. ∀x:(num → num). j ∈ S ∧ x ∈ cone_assignments(E₂) ⇒ finite(E₂.body(x).labels(w(j)))) ∧ " +
					"(∀j:num. ∀x y:(num → num). " +
					"    j ∈ S ∧ " +
					"    x ∈ cone_assignments(E₂) ∧ " +
					"    y ∈ cone_assignments(E₂) ∧ " +
					"    (∀i:num. i < E₂.arity ∧ sector_within(E₂.sector(i), I) ⇒ x(i) = y(i)) ⇒ " +
					"    h(j, x) = h(j, y)) ∧ " +
					"injective_on({i:num | i < n + 1}, «legsAtD») ∧ " +
					"(∀i:num. i < n + 1 ⇒ «legsAtD»(i) < E₂.legs ∧ E₂.site(«legsAtD»(i)) = d) ∧ " +
					"(∀i:num. ∀x:(num → num). ∀y:(num → num → num). " +
					"    i < n + 1 ∧ x ∈ cone_assignments(E₂) ∧ E₂.body(x).coeff(y) ≠ K.zero ⇒ " +
					"    y(«legsAtD»(i)) = «readAtD»(i, x)) ∧ " +
					"(∀i:num. ∀x:(num → num). " +
					"    i < n + 1 ∧ x ∈ cone_assignments(E₂) ⇒ finite(E₂.body(x).labels(«legsAtD»(i)))) ∧ " +
					"(∀x y:(num → num). " +
					"    x ∈ cone_assignments(E₂) ∧ " +
					"    y ∈ cone_assignments(E₂) ∧ " +
					"    (∀j:num. j ∈ S ⇒ h(j, x) = h(j, y)) ∧ " +
					"    (∀i:num. i < n + 1 ⇒ «readAtD»(i, x) = «readAtD»(i, y)) ⇒ " +
					"    f(x) = f(y))",
				Abbrev: Abbrev{
					// The legs read at d in E₂: the legs ρ, and the leg of the second tap.
					{Name: "legsAtD", Text: "λi:num. COND(i < n, ρ(i), E₁.legs)"},
					// The labels they read: v on the legs ρ, the label of c's value on the tap's leg.
					{Name: "readAtD", Text: "λi:num. λx:(num → num). COND(i < n, v(i, x), number_label(c(x)))"},
				},
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					I *Expr[Prod[Real, Real]],
					d *Arrow[Nat, Real],
					S *Expr[Set[Nat]],
					q *Expr[Nat],
					E, E1, E2 *Expr[ConeContext[A]],
					w *Arrow[Nat, Nat],
					h *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]],
					f *Arrow[Fun[Nat, Nat], Nat],
					n *Expr[Nat],
					ρ *Arrow[Nat, Nat],
					v *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]],
					c *Arrow[Fun[Nat, Nat], Nat],
					isField, dPlane, contextE, first, second, above, readsH, finiteH, localH Fact,
					rhoInjective, rhoAtD, rhoReads, rhoFinite, determined, sameLabel Fact,
				) {
					site := a.TermAs[Fun[Nat, Real]]("E.site(w(q))")
					siteInPlane := a.Have(
						"the leg w(q) of the tap q stands at a site of the plane",
						"E.site(w(q)) ∈ vec_plane",
						By(cone_context.ConeLegsInPlane.Read(contextE), above.At(q), set_basic.InInsert))
					e1 := tapStructureClauses(
						a,
						a.Have(
							"tapping c at the site of w(q) gives a context E₁ with E's variables and one more leg there",
							"cone_context_on(K, ν, E₁) ∧ "+
								"cone_assignments(E₁) = cone_assignments(E) ∧ "+
								"E₁.arity = E.arity ∧ "+
								"(∀i:num. i < E.arity ⇒ E₁.alphabet(i) = E.alphabet(i) ∧ E₁.sector(i) = E.sector(i)) ∧ "+
								"E₁.legs = E.legs + 1 ∧ "+
								"(∀j:num. E₁.site(j) = COND(j < E.legs, E.site(j), E.site(w(q)))) ∧ "+
								"(∀x:(num → num). ∀j:num. "+
								"    E₁.body(x).labels(j) = "+
								"    COND(j < E.legs, "+
								"        E.body(x).labels(j), "+
								"        COND(j - E.legs = 0, "+
								"            {number_label(c(y)) | y | y ∈ cone_assignments(E)}, "+
								"            {λk:num. 0}))) ∧ "+
								"finite({number_label(c(y)) | y | y ∈ cone_assignments(E)}) ∧ "+
								"(∀x:(num → num). ∀y:(num → num → num). "+
								"    x ∈ cone_assignments(E) ∧ E₁.body(x).coeff(y) ≠ K.zero ⇒ "+
								"    E.body(x).coeff(λj:num. COND(j < E.legs, y(j), λk:num. 0)) ≠ K.zero ∧ "+
								"    y(E.legs) = number_label(c(x)))",
							first.Rw(),
							By(
								isField,
								siteInPlane,
								contextE,
								At(cone_tap.ConeTapStructure, K, ν, E, c, site),
								At(cone_tap.ConeTapFields, K, E, c, site),
								At(cone_tap.ConeTapLabels, K, E, c, site))))
					e2 := tapStructureClauses(
						a,
						a.Have(
							"tapping c again, at d, gives a context E₂ with E₁'s variables and one more leg at d",
							"cone_context_on(K, ν, E₂) ∧ "+
								"cone_assignments(E₂) = cone_assignments(E₁) ∧ "+
								"E₂.arity = E₁.arity ∧ "+
								"(∀i:num. i < E₁.arity ⇒ E₂.alphabet(i) = E₁.alphabet(i) ∧ E₂.sector(i) = E₁.sector(i)) ∧ "+
								"E₂.legs = E₁.legs + 1 ∧ "+
								"(∀j:num. E₂.site(j) = COND(j < E₁.legs, E₁.site(j), d)) ∧ "+
								"(∀x:(num → num). ∀j:num. "+
								"    E₂.body(x).labels(j) = "+
								"    COND(j < E₁.legs, "+
								"        E₁.body(x).labels(j), "+
								"        COND(j - E₁.legs = 0, "+
								"            {number_label(c(y)) | y | y ∈ cone_assignments(E₁)}, "+
								"            {λk:num. 0}))) ∧ "+
								"finite({number_label(c(y)) | y | y ∈ cone_assignments(E₁)}) ∧ "+
								"(∀x:(num → num). ∀y:(num → num → num). "+
								"    x ∈ cone_assignments(E₁) ∧ E₂.body(x).coeff(y) ≠ K.zero ⇒ "+
								"    E₁.body(x).coeff(λj:num. COND(j < E₁.legs, y(j), λk:num. 0)) ≠ K.zero ∧ "+
								"    y(E₁.legs) = number_label(c(x)))",
							second.Rw(),
							By(
								isField,
								dPlane,
								e1.context,
								At(cone_tap.ConeTapStructure, K, ν, E1, c, d),
								At(cone_tap.ConeTapFields, K, E1, c, d),
								At(cone_tap.ConeTapLabels, K, E1, c, d))))
					belowLegs := a.Have(
						"on the legs of E, E₂ keeps E's labels and sites",
						Statement{
							Binders:    "∀x:(num → num). ∀j:num.",
							Hypotheses: []string{"j < E.legs"},
							Conclusion: "E₂.body(x).labels(j) = E.body(x).labels(j) ∧ E₂.site(j) = E.site(j)",
						},
						ByArith(e1.labels, e2.labels, e1.sites, e2.sites, e1.legs))
					cutTwice := a.Have(
						"cutting labels back to E₁'s legs and then to E's is cutting them back to E's",
						"∀y:(num → num → num). "+
							"    (λj:num. COND(j < E.legs, COND(j < E₁.legs, y(j), λk:num. 0), λk:num. 0)) = "+
							"    λj:num. COND(j < E.legs, y(j), λk:num. 0)",
						Derive(func(r *Argument) {
							r.FixAs[Op[Nat]]("y")
							r.Show(
								"at every leg",
								Funext(),
								Derive(func(s *Argument) {
									s.FixAs[Nat]("j")
									s.FixAs[Nat]("u")
									s.Cases(s.TermAs[Bool]("j < E.legs"))
									s.When(
										"a leg of E is a leg of E₁",
										func(t *Argument, onE Fact) {
											onE1 := t.Have(
												"j is below E₁'s legs too",
												"j < E₁.legs",
												ByArith(onE, e1.legs))
											t.Show(
												"so neither cut moves its label",
												By(onE, onE1))
										})
									s.Otherwise(
										"past E's legs both cuts read the empty label",
										func(t *Argument, past Fact) {
											t.Show(
												"as both read it",
												By(past))
										})
								}))
						}))
					nonzeroOnE := a.Have(
						"a nonzero coefficient of E₂ restricts to one of E and reads c's value on E₁'s new leg",
						Statement{
							Binders: "∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
								"E₂.body(x).coeff(y) ≠ K.zero",
							},
							Conclusion: "E.body(x).coeff(λj:num. COND(j < E.legs, y(j), λk:num. 0)) ≠ K.zero ∧ " +
								"y(E₁.legs) = number_label(c(x))",
						},
						By(cutTwice, e1.nonzero, e2.nonzero, e1.assignments))

					aboveOnE2 := a.Have(
						"in E₂ the taps of S still stand above d",
						"∀j:num. j ∈ S ⇒ w(j) < E₂.legs ∧ (λk:num. d(k) - E₂.site(w(j), k)) ∈ sector_rear_cone(I)",
						Derive(func(r *Argument) {
							j := r.FixAs[Nat]("j")
							inS := r.Assume()
							onE := r.Have(
								"as they do in E",
								"w(j) < E.legs ∧ (λk:num. d(k) - E.site(w(j), k)) ∈ sector_rear_cone(I)",
								By(above.At(j), inS, set_basic.InInsert))
							r.Show(
								"E₂ keeping their sites",
								ByArith(
									onE,
									belowLegs.At(r.TermAs[Fun[Nat, Nat]]("λm:num. 0"), r.TermAs[Nat]("w(j)")),
									e1.legs,
									e2.legs))
						}))
					readsOnE2 := a.Have(
						"there they read h",
						Statement{
							Binders: "∀j:num. ∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"j ∈ S",
								"x ∈ cone_assignments(E₂)",
								"E₂.body(x).coeff(y) ≠ K.zero",
							},
							Conclusion: "y(w(j)) = h(j, x)",
						},
						Derive(func(r *Argument) {
							j := r.FixAs[Nat]("j")
							x := r.FixAs[Fun[Nat, Nat]]("x")
							y := r.FixAs[Op[Nat]]("y")
							nonzero := r.Assume()
							r.Show(
								"as E's coefficient at the cut labels is not zero",
								By(
									nonzero,
									nonzeroOnE.At(x, y),
									readsH.At(j, x, r.TermAs[Op[Nat]]("λi:num. COND(i < E.legs, y(i), λk:num. 0)")),
									above.At(j),
									e1.assignments,
									e2.assignments,
									set_basic.InInsert))
						}))
					finiteOnE2 := a.Have(
						"with finitely many labels",
						"∀j:num. ∀x:(num → num). j ∈ S ∧ x ∈ cone_assignments(E₂) ⇒ finite(E₂.body(x).labels(w(j)))",
						Derive(func(r *Argument) {
							j := r.FixAs[Nat]("j")
							x := r.FixAs[Fun[Nat, Nat]]("x")
							tapAt := r.Assume()
							r.Show(
								"E's labels there",
								By(
									tapAt,
									belowLegs.At(x, r.TermAs[Nat]("w(j)")),
									finiteH.At(j, x),
									above.At(j),
									e1.assignments,
									e2.assignments,
									set_basic.InInsert))
						}))
					sectorsOnE2 := a.Have(
						"read off the variables of sectors within I",
						Statement{
							Binders: "∀j:num. ∀x y:(num → num).",
							Hypotheses: []string{
								"j ∈ S",
								"x ∈ cone_assignments(E₂)",
								"y ∈ cone_assignments(E₂)",
								"∀i:num. i < E₂.arity ∧ sector_within(E₂.sector(i), I) ⇒ x(i) = y(i)",
							},
							Conclusion: "h(j, x) = h(j, y)",
						},
						Derive(func(r *Argument) {
							j := r.FixAs[Nat]("j")
							x := r.FixAs[Fun[Nat, Nat]]("x")
							y := r.FixAs[Fun[Nat, Nat]]("y")
							agreeing := r.Assume()
							r.Show(
								"E₂ having E's variables",
								By(
									agreeing,
									localH.At(j, x, y),
									e1.assignments,
									e2.assignments,
									e1.arity,
									e2.arity,
									e1.variables,
									e2.variables,
									set_basic.InInsert))
						}))
					legsInjective := a.Have(
						"the legs ρ and E₁'s new leg are distinct legs",
						"injective_on({i:num | i < n + 1}, λi:num. COND(i < n, ρ(i), E₁.legs))",
						Simp(Fwd(functions.InjectiveOnDef)),
						Derive(func(r *Argument) {
							i := r.FixAs[Nat]("i")
							j := r.FixAs[Nat]("j")
							same := r.Assume()
							r.Cases(r.TermAs[Bool]("i < n ∧ j < n"))
							r.When(
								"two legs ρ: ρ is one-to-one",
								func(s *Argument, both Fact) {
									s.Show(
										"so they are one",
										By(rhoInjective, both, same, functions.InjectiveOnDef))
								})
							r.Otherwise(
								"E₁'s new leg lies past every leg ρ",
								func(s *Argument, notBoth Fact) {
									s.Show(
										"so it meets none of them",
										ByArith(notBoth, rhoAtD.At(i), rhoAtD.At(j), same, e1.legs))
								})
						}))
					atDOnE2 := a.Have(
						"they all stand at d",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < n + 1"},
							Conclusion: "COND(i < n, ρ(i), E₁.legs) < E₂.legs ∧ E₂.site(COND(i < n, ρ(i), E₁.legs)) = d",
						},
						Derive(func(r *Argument) {
							i := r.FixAs[Nat]("i")
							r.Assume()
							r.Cases(r.TermAs[Bool]("i < n"))
							r.When(
								"a leg ρ(i) of E stands at d in E₂ as in E",
								func(s *Argument, below Fact) {
									s.Show(
										"E₂ keeping its site",
										ByArith(
											below,
											rhoAtD.At(i),
											belowLegs.At(s.TermAs[Fun[Nat, Nat]]("λm:num. 0"), s.TermAs[Nat]("ρ(i)")),
											e1.legs,
											e2.legs))
								})
							r.Otherwise(
								"E₁'s new leg is E₂'s tap at d",
								func(s *Argument, past Fact) {
									s.Show(
										"standing at d",
										ByArith(past, e2.sites.At(s.TermAs[Nat]("E₁.legs")), e2.legs))
								})
						}))
					readsNewLegs := a.Have(
						"there the legs ρ read v and E₁'s new leg reads c",
						Statement{
							Binders: "∀i:num. ∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"i < n + 1",
								"x ∈ cone_assignments(E₂)",
								"E₂.body(x).coeff(y) ≠ K.zero",
							},
							Conclusion: "y(COND(i < n, ρ(i), E₁.legs)) = COND(i < n, v(i, x), number_label(c(x)))",
						},
						Derive(func(r *Argument) {
							i := r.FixAs[Nat]("i")
							x := r.FixAs[Fun[Nat, Nat]]("x")
							y := r.FixAs[Op[Nat]]("y")
							nonzero := r.Assume()
							onE := r.Have(
								"E's coefficient at the cut labels is not zero, and the new leg reads c",
								"x ∈ cone_assignments(E) ∧ "+
									"E.body(x).coeff(λj:num. COND(j < E.legs, y(j), λk:num. 0)) ≠ K.zero ∧ "+
									"y(E₁.legs) = number_label(c(x))",
								By(nonzero, nonzeroOnE.At(x, y), e1.assignments, e2.assignments))
							r.Cases(r.TermAs[Bool]("i < n"))
							r.When(
								"a leg ρ(i) of E reads v",
								func(s *Argument, below Fact) {
									s.Show(
										"where E's coefficient is not zero",
										ByArith(
											below,
											onE,
											rhoReads.At(i, x, s.TermAs[Op[Nat]]("λj:num. COND(j < E.legs, y(j), λk:num. 0)")),
											rhoAtD.At(i)))
								})
							r.Otherwise(
								"E₁'s new leg reads c",
								func(s *Argument, past Fact) {
									s.Show(
										"as the restriction says",
										By(Normalized, past, onE))
								})
						}))
					finiteNewLegs := a.Have(
						"each with finitely many labels",
						Statement{
							Binders:    "∀i:num. ∀x:(num → num).",
							Hypotheses: []string{"i < n + 1", "x ∈ cone_assignments(E₂)"},
							Conclusion: "finite(E₂.body(x).labels(COND(i < n, ρ(i), E₁.legs)))",
						},
						Derive(func(r *Argument) {
							i := r.FixAs[Nat]("i")
							x := r.FixAs[Fun[Nat, Nat]]("x")
							legAt := r.Assume()
							r.Cases(r.TermAs[Bool]("i < n"))
							r.When(
								"on a leg ρ(i), E's labels",
								func(s *Argument, below Fact) {
									s.Show(
										"finitely many",
										By(
											below,
											legAt,
											belowLegs.At(x, s.TermAs[Nat]("ρ(i)")),
											rhoFinite.At(i, x),
											rhoAtD.At(i),
											e1.assignments,
											e2.assignments))
								})
							r.Otherwise(
								"on E₁'s new leg, the labels of c's values",
								func(s *Argument, past Fact) {
									s.Show(
										"finitely many",
										ByArith(past, e2.labels.At(x, s.TermAs[Nat]("E₁.legs")), e2.finite))
								})
						}))
					readOffOnE2 := a.Have(
						"and f reads only the taps of S and the legs at d of E₂",
						Statement{
							Binders: "∀x y:(num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E₂)",
								"y ∈ cone_assignments(E₂)",
								"∀j:num. j ∈ S ⇒ h(j, x) = h(j, y)",
								"∀i:num. " +
									"    i < n + 1 ⇒ " +
									"    COND(i < n, v(i, x), number_label(c(x))) = COND(i < n, v(i, y), number_label(c(y)))",
							},
							Conclusion: "f(x) = f(y)",
						},
						Derive(func(r *Argument) {
							x := r.FixAs[Fun[Nat, Nat]]("x")
							y := r.FixAs[Fun[Nat, Nat]]("y")
							agree := r.Conjuncts(
								r.Assume(),
								"x is an assignment of E₂",
								"so is y",
								"the taps of S read one label at both",
								"and so do the legs at d")
							sameNewLabel := r.Have(
								"the new leg reads one label at both",
								"number_label(c(x)) = number_label(c(y))",
								ByArith(agree[3].At(n)))
							sameCodes := r.Have(
								"so they have one code",
								"c(x) = c(y)",
								By(
									sameNewLabel,
									site_tensor.NumberLabelDef.At(r.TermAs[Nat]("c(x)"), r.TermAs[Nat]("0")),
									site_tensor.NumberLabelDef.At(r.TermAs[Nat]("c(y)"), r.TermAs[Nat]("0"))))
							onE := r.Have(
								"they are assignments of E",
								"x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E)",
								By(agree[0], agree[1], e1.assignments, e2.assignments))
							tapQAgrees := r.Have(
								"so the tap q reads one label at both",
								"h(q, x) = h(q, y)",
								By(onE, sameCodes, sameLabel))
							legsAgree := r.Have(
								"and the legs ρ read one label at both",
								"∀i:num. i < n ⇒ v(i, x) = v(i, y)",
								Derive(func(s *Argument) {
									i := s.FixAs[Nat]("i")
									below := s.Assume()
									s.Show(
										"as they do on E₂",
										ByArith(agree[3].At(i), below))
								}))
							tapsAgree := r.Have(
								"so every tap of insert(q, S) reads one label at both",
								"∀j:num. j ∈ insert(q, S) ⇒ h(j, x) = h(j, y)",
								Derive(func(s *Argument) {
									j := s.FixAs[Nat]("j")
									tap := s.Assume()
									s.Cases(s.TermAs[Bool]("j = q"))
									s.When(
										"the tap q",
										func(t *Argument, isQ Fact) {
											t.Show(
												"reads one label at both",
												isQ.Rw(),
												By(tapQAgrees))
										})
									s.Otherwise(
										"a tap of S",
										func(t *Argument, notQ Fact) {
											t.Show(
												"reads one label at both",
												By(Normalized, tap, notQ, set_basic.InInsert, agree[2].At(j)))
										})
								}))
							r.Show(
								"so f reads one value at both",
								By(onE, tapsAgree, legsAgree, determined.At(x, y)))
						}))
					a.Show(
						"so E₂ is a context that meets the hypotheses of the claim for the "+
							"taps of S, the leg of the second tap read at d beside the legs ρ",
						By(
							e2.context,
							aboveOnE2,
							readsOnE2,
							finiteOnE2,
							sectorsOnE2,
							legsInjective,
							atDOnE2,
							readsNewLegs,
							finiteNewLegs,
							readOffOnE2))
				})
			// The claim with n further legs ρ(i), i < n, standing at d itself and reading v(i, ·), which f
			// may read beside the taps: by induction on the finite set J of taps above d.
			generalized := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀I:prod(real, real). " +
					"∀d:(num → real). " +
					"∀J:set(num). " +
					"∀E:cone_context(A). " +
					"∀w:(num → num). " +
					"∀h:(num → (num → num) → num → num). " +
					"∀f:((num → num) → num). " +
					"∀n:num. " +
					"∀ρ:(num → num). " +
					"∀v:(num → (num → num) → num → num).",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"fst(I) < snd(I)",
					"d ∈ vec_plane",
					"finite(J)",
					"cone_context_on(K, ν, E)",
					"∀j:num. j ∈ J ⇒ w(j) < E.legs ∧ (λk:num. d(k) - E.site(w(j), k)) ∈ sector_rear_cone(I)",
					"∀j:num. ∀x:(num → num). ∀y:(num → num → num). " +
						"    j ∈ J ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(w(j)) = h(j, x)",
					"∀j:num. ∀x:(num → num). j ∈ J ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(w(j)))",
					"∀j:num. ∀x y:(num → num). " +
						"    j ∈ J ∧ " +
						"    x ∈ cone_assignments(E) ∧ " +
						"    y ∈ cone_assignments(E) ∧ " +
						"    (∀i:num. i < E.arity ∧ sector_within(E.sector(i), I) ⇒ x(i) = y(i)) ⇒ " +
						"    h(j, x) = h(j, y)",
					"injective_on({i:num | i < n}, ρ)",
					"∀i:num. i < n ⇒ ρ(i) < E.legs ∧ E.site(ρ(i)) = d",
					"∀i:num. ∀x:(num → num). ∀y:(num → num → num). " +
						"    i < n ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(ρ(i)) = v(i, x)",
					"∀i:num. ∀x:(num → num). i < n ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(ρ(i)))",
					"∀x y:(num → num). " +
						"    x ∈ cone_assignments(E) ∧ " +
						"    y ∈ cone_assignments(E) ∧ " +
						"    (∀j:num. j ∈ J ⇒ h(j, x) = h(j, y)) ∧ " +
						"    (∀i:num. i < n ⇒ v(i, x) = v(i, y)) ⇒ " +
						"    f(x) = f(y)",
				},
				Conclusion: "cone_value(K, p, cone_tap(K, E, f, d)) = cone_value(K, p, E)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					I *Expr[Prod[Real, Real]],
					d *Arrow[Nat, Real],
					J *Expr[Set[Nat]],
					functional, sector, dPlane, finiteJ Fact,
				) {
					isField := ultrametric_log_abs.LogAbsField.Read(
						tensor_functional.TensorFunctionalValuation.Read(functional))
					a.Show(
						"by induction on the finite set J of taps above d",
						ByInduction(finite_set.FiniteInductFresh, finiteJ,
							Case(
								"with no tap above d, f reads the legs at d alone, and a tap at their site is free",
								Derive(func(b *Argument) {
									E := b.FixAs[ConeContext[A]]("E")
									b.FixAs[Fun[Nat, Nat]]("w")
									b.FixAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("h")
									f := b.FixAs[Fun[Fun[Nat, Nat], Nat]]("f")
									n := b.FixAs[Nat]("n")
									ρ := b.FixAs[Fun[Nat, Nat]]("ρ")
									v := b.FixAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("v")
									given := b.Conjuncts(
										b.Assume(),
										"E is a context",
										"the taps stand above d, vacuous with no tap",
										"they read h, vacuous too",
										"with finitely many labels, vacuous too",
										"read off the variables of sectors within I, vacuous too",
										"ρ is one-to-one below n",
										"the legs ρ stand at d",
										"where they read v",
										"each with finitely many labels",
										"and f reads the legs at d beside no tap")
									contextE, rhoInjective, rhoAtD, rhoReads, rhoFinite, determined :=
										given[0], given[5], given[6], given[7], given[8], given[9]
									legsAlone := b.Have(
										"f reads the labels the legs at d carry",
										Statement{
											Binders: "∀x y:(num → num).",
											Hypotheses: []string{
												"x ∈ cone_assignments(E)",
												"y ∈ cone_assignments(E)",
												"∀i:num. i < n ⇒ v(i, x) = v(i, y)",
											},
											Conclusion: "f(x) = f(y)",
										},
										By(determined, set_basic.NotInEmpty))
									b.Show(
										"so tapping f at their site d is free",
										By(
											legsAlone,
											rhoReads,
											rhoFinite,
											rhoAtD,
											rhoInjective,
											dPlane,
											contextE,
											functional,
											At(ConeSiteReadTapFree, K, ν, p, E, n, ρ, v, f, d)))
								})),
							Case(
								"one more tap q: tap a code of its label at its site, move that down to d, and read it there",
								Derive(func(b *Argument) {
									q := b.FixAs[Nat]("q")
									S := b.FixAs[Set[Nat]]("S")
									induction := b.Conjuncts(
										b.Assume(),
										"the claim holds for the taps of S, at every context and legs at d",
										"q is not a tap of S",
										"S is finite")
									claimS := induction[0]
									E := b.FixAs[ConeContext[A]]("E")
									w := b.FixAs[Fun[Nat, Nat]]("w")
									h := b.FixAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("h")
									f := b.FixAs[Fun[Fun[Nat, Nat], Nat]]("f")
									n := b.FixAs[Nat]("n")
									ρ := b.FixAs[Fun[Nat, Nat]]("ρ")
									v := b.FixAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("v")
									given := b.Conjuncts(
										b.Assume(),
										"E is a context",
										"every tap of insert(q, S) stands above d across I",
										"reading h there",
										"with finitely many labels",
										"a label read off the variables of sectors within I",
										"ρ is one-to-one below n",
										"the legs ρ stand at d",
										"where they read v",
										"each with finitely many labels",
										"and f reads only the taps and the legs at d")
									contextE, above, readsH, finiteH, localH, rhoInjective, rhoAtD, rhoReads, rhoFinite, determined :=
										given[0], given[1], given[2], given[3], given[4], given[5], given[6], given[7], given[8], given[9]

									tapQ := b.Conjuncts(
										b.Have(
											"the tap q is one of them",
											"w(q) < E.legs ∧ "+
												"(λk:num. d(k) - E.site(w(q), k)) ∈ sector_rear_cone(I) ∧ "+
												"(∀x:(num → num). ∀y:(num → num → num). "+
												"    x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(w(q)) = h(q, x)) ∧ "+
												"(∀x:(num → num). x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(w(q)))) ∧ "+
												"(∀x y:(num → num). "+
												"    x ∈ cone_assignments(E) ∧ "+
												"    y ∈ cone_assignments(E) ∧ "+
												"    (∀i:num. i < E.arity ∧ sector_within(E.sector(i), I) ⇒ x(i) = y(i)) ⇒ "+
												"    h(q, x) = h(q, y))",
											By(readsH.At(q), localH.At(q), finiteH.At(q), above.At(q), set_basic.InInsert)),
										"its leg w(q) is a leg of E",
										"d lies in the rear cone of I from its site",
										"where it reads h(q, ·)",
										"with finitely many labels",
										"read off the variables of sectors within I")
									legQ, belowQ, readsQ, finiteQ, localQ := tapQ[0], tapQ[1], tapQ[2], tapQ[3], tapQ[4]
									c, coded := b.UnpackAs[Fun[Fun[Nat, Nat], Nat]](
										GroupPremises(
											cone_context.ConeAssignmentsFinite.Read(contextE),
											finite_set.FiniteValueCode.At(
												b.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(E)"),
												b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). h(q, z)"))),
										"c")
									codes := b.Conjuncts(
										coded,
										"assignments where h(q, ·) reads one label have one code",
										"and assignments of E with one code have one label h(q, ·)")
									sameCode, sameLabel := codes[0], codes[1]
									site := b.TermAs[Fun[Nat, Real]]("E.site(w(q))")
									siteInPlane := b.Have(
										"the leg w(q) stands at a site of the plane",
										"E.site(w(q)) ∈ vec_plane",
										By(cone_context.ConeLegsInPlane.Read(contextE), legQ))

									E1, first := b.LetAs[ConeContext[A]]("E₁", "cone_tap(K, E, c, E.site(w(q)))")
									tapped := b.Conjuncts(
										b.Have(
											"tapping c at the site of w(q) gives a context E₁ with E's assignments and variables",
											"cone_context_on(K, ν, E₁) ∧ "+
												"cone_assignments(E₁) = cone_assignments(E) ∧ "+
												"E₁.arity = E.arity ∧ "+
												"(∀i:num. i < E.arity ⇒ E₁.alphabet(i) = E.alphabet(i) ∧ E₁.sector(i) = E.sector(i))",
											first.Rw(),
											By(
												isField,
												siteInPlane,
												contextE,
												At(cone_tap.ConeTapStructure, K, ν, E, c, site),
												At(cone_tap.ConeTapFields, K, E, c, site))),
										"E₁ is a context",
										"on the assignments of E",
										"of its arity",
										"with its alphabets and sectors")
									contextE1, assignmentsE1, arityE1, variablesE1 := tapped[0], tapped[1], tapped[2], tapped[3]
									firstFree := b.Have(
										"tapping c at the site of w(q) is free, c being read off the one leg w(q) there",
										"cone_value(K, p, E₁) = cone_value(K, p, E)",
										By(
											Normalized,
											first,
											functional,
											contextE,
											legQ,
											readsQ,
											finiteQ,
											sameCode,
											At(
												oneLegFree,
												K,
												ν,
												p,
												E,
												b.TermAs[Nat]("w(q)"),
												b.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λz:(num → num). h(q, z)"),
												c)))
									explicitTap := b.Have(
										"in E₁ a leg at the site of w(q) carries c's value explicitly",
										"cone_explicit_tap(K, E₁, c, E.site(w(q)))",
										By(Normalized, isField, first, siteInPlane, contextE, cone_tap.ConeTapContext.At(K, ν, E, c, site)))
									typed := b.Have(
										"c is a value of type I on E₁: h(q, ·) reads only the variables of sectors within I",
										"cone_type(E₁, I, c)",
										Simp(Fwd(cone_context.ConeTypeDef)),
										Derive(func(r *Argument) {
											r.FixAs[Fun[Nat, Nat]]("x")
											r.FixAs[Fun[Nat, Nat]]("y")
											agreeing := r.Assume()
											onE := r.Have(
												"they are assignments of E agreeing on its variables of sectors within I",
												"x ∈ cone_assignments(E) ∧ "+
													"y ∈ cone_assignments(E) ∧ "+
													"(∀i:num. i < E.arity ∧ sector_within(E.sector(i), I) ⇒ x(i) = y(i))",
												By(variablesE1, assignmentsE1, arityE1, agreeing))
											r.Show(
												"so h(q, ·) reads one label at both, and c one code",
												By(onE, localQ, sameCode))
										}))
									E2, second := b.LetAs[ConeContext[A]]("E₂", "cone_tap(K, E₁, c, d)")
									secondFree := b.Have(
										"and moving that tap down to d is free, d lying in the rear cone of I from the site of w(q)",
										"cone_value(K, p, E₂) = cone_value(K, p, E₁)",
										By(
											Normalized,
											second,
											sector,
											belowQ,
											contextE1,
											typed,
											functional,
											explicitTap,
											At(ConeTapCopyFree, K, ν, p, E1, I, c, site, d)))
									readOnE2 := b.Have(
										"E₂ meets the hypotheses of the claim for S, the leg of the second "+
											"tap read at d beside the legs ρ: tapping f at d is free there",
										"cone_value(K, p, cone_tap(K, E₂, f, d)) = cone_value(K, p, E₂)",
										By(
											claimS.At(
												E2,
												w,
												h,
												f,
												b.TermAs[Nat]("n + 1"),
												b.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < n, ρ(i), E₁.legs)"),
												b.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]](
													"λi:num. λx:(num → num). COND(i < n, v(i, x), number_label(c(x)))")),
											isField,
											dPlane,
											contextE,
											first,
											second,
											above,
											readsH,
											finiteH,
											localH,
											rhoInjective,
											rhoAtD,
											rhoReads,
											rhoFinite,
											determined,
											sameLabel,
											At(twoTapsKeep, K, ν, I, d, S, q, E, E1, E2, w, h, f, n, ρ, v, c)))

									tapsOfF := b.Have(
										"E and E₁ tapped with f at d are contexts",
										"cone_context_on(K, ν, cone_tap(K, E, f, d)) ∧ cone_context_on(K, ν, cone_tap(K, E₁, f, d))",
										By(
											isField,
											dPlane,
											contextE,
											contextE1,
											cone_tap.ConeTapContext.At(K, ν, E, f, d),
											cone_tap.ConeTapContext.At(K, ν, E1, f, d),
											cone_context.ConeExtensionContext))
									upper := b.CalcLeibniz(real_order_ring.OrderCalc(b.Ctx()),
										b.TermAs[Real]("cone_value(K, p, cone_tap(K, E, f, d))"),
										LeLeg(
											b.TermAs[Real]("cone_value(K, p, cone_tap(K, cone_tap(K, E, f, d), c, E.site(w(q))))"),
											"a further tap of c at the site of w(q) does not lower it",
											By(
												functional,
												tapsOfF,
												siteInPlane,
												At(cone_tap.ConeTapMonotone, K, ν, p, b.TermAs[ConeContext[A]]("cone_tap(K, E, f, d)"), c, site))),
										EqLeg(
											b.TermAs[Real]("cone_value(K, p, cone_tap(K, E₁, f, d))"),
											"the taps of f and c commute",
											By(
												functional,
												contextE,
												dPlane,
												siteInPlane,
												first,
												At(cone_tap.ConeTapsCommute, K, ν, p, E, f, c, d, site))),
										LeLeg(
											b.TermAs[Real]("cone_value(K, p, cone_tap(K, cone_tap(K, E₁, f, d), c, d))"),
											"a further tap of c at d does not lower it",
											By(
												functional,
												tapsOfF,
												dPlane,
												At(cone_tap.ConeTapMonotone, K, ν, p, b.TermAs[ConeContext[A]]("cone_tap(K, E₁, f, d)"), c, d))),
										EqLeg(
											b.TermAs[Real]("cone_value(K, p, cone_tap(K, E₂, f, d))"),
											"the taps of f and c commute",
											By(functional, contextE1, dPlane, second, At(cone_tap.ConeTapsCommute, K, ν, p, E1, f, c, d, d))))
									lower := b.Have(
										"a tap of f does not lower the value",
										"cone_value(K, p, E) ≤ cone_value(K, p, cone_tap(K, E, f, d))",
										By(functional, contextE, dPlane, At(cone_tap.ConeTapMonotone, K, ν, p, E, f, d)))
									b.Show(
										"so tapping f at d is free",
										ByArith(upper, readOnE2, secondFree, firstFree, lower))
								}))))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					E *Expr[ConeContext[A]],
					I *Expr[Prod[Real, Real]],
					J *Expr[Set[Nat]],
					w *Arrow[Nat, Nat],
					h *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]],
					f *Arrow[Fun[Nat, Nat], Nat],
					d *Arrow[Nat, Real],
					functional, context, sector, dPlane, finiteJ, above, reads, finitely, sectorRead, readOff Fact,
				) {
					noLegs := a.Have(
						"there are no legs below 0 at d to read",
						"injective_on({i:num | i < 0}, λi:num. 0) ∧ "+
							"(∀i:num. i < 0 ⇒ 0 < E.legs ∧ E.site(0) = d) ∧ "+
							"(∀i:num. ∀x:(num → num). ∀y:(num → num → num). "+
							"    i < 0 ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(0) = (λk:num. 0)) ∧ "+
							"(∀i:num. ∀x:(num → num). i < 0 ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(0)))",
						ByArith(functions.InjectiveOnDef))
					tapsAlone := a.Have(
						"f reads the taps beside no legs at d",
						Statement{
							Binders: "∀x y:(num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
								"y ∈ cone_assignments(E)",
								"∀j:num. j ∈ J ⇒ h(j, x) = h(j, y)",
								"∀i:num. i < 0 ⇒ (λk:num. 0) = (λk:num. 0)",
							},
							Conclusion: "f(x) = f(y)",
						},
						By(readOff))
					a.Show(
						"this is the claim with no legs at d read",
						By(
							At(
								generalized,
								K,
								ν,
								p,
								I,
								d,
								J,
								E,
								w,
								h,
								f,
								a.TermAs[Nat]("0"),
								a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
								a.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("λi:num. λx:(num → num). λk:num. 0")),
							functional,
							sector,
							dPlane,
							finiteJ,
							context,
							above,
							reads,
							finitely,
							sectorRead,
							noLegs,
							tapsAlone))
				})
		}),
})}

// ConeLowTapFree — far enough down the vertical axis a tap of any value of a context costs nothing,
// in the context and, read at the old part, in every extension of it. One sector I holds every
// sector of C (plane_sector.SectorsWithinOne), so a value of the assignments of C has type I, and below some
// height a the point (0, c) lies in the rear cone of I from every leg of C
// (plane_sector.DepthSiteBelowPoints). The separating taps of C tell the assignments apart, so any value g is read
// off them, and an extension keeps them on legs at the same sites, read at the old part: in both the
// tap of g at (0, c) is read off taps above it (ConeReadTapFree).
var ConeLowTapFree = coneLowTapFreeThm{family.Add(registry.ProofEntry{
	Name: "ConeLowTapFree",
	Key:  "prop_207011ceda522179",
	Reading: "Far enough down the vertical axis, a tap of any value of " +
		"a context leaves its cone value unchanged, and so does the tap of " +
		"that value read at the old part in every extension of the context.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀g:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "∃a:real. ∀c:real. " +
			"    c ≤ a ⇒ " +
			"    cone_value(K, p, cone_tap(K, C, g, depth_site(c))) = cone_value(K, p, C) ∧ " +
			"    (∀E:cone_context(A). ∀u:(num → num). " +
			"        cone_extension(K, ν, C, E, u) ⇒ " +
			"        cone_value(K, " +
			"            p, " +
			"            cone_tap(K, " +
			"                E, " +
			"                λx:(num → num). g(cone_assignment_pull(C.arity, u, x)), " +
			"                depth_site(c))) = " +
			"        cone_value(K, p, E))",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		g *Arrow[Fun[Nat, Nat], Nat],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
	) {
		J, l, separating := arg.Unpack2(cone_context.ConeSeparatingTaps.Read(context), "J", "l")
		taps := arg.Conjuncts(
			arg.Unfolded(separating, cone_context.ConeSeparatingDef),
			"the separating taps are legs of C",
			"with finitely many labels",
			"on the leg j a nonzero coefficient at x carries the label l(j, x)",
			"and the labels tell the assignments apart")
		tapsAreLegs, tapsFinite, tapsRead, tapsSeparate := taps[0], taps[1], taps[2], taps[3]
		finiteTaps := arg.Have(
			"so there are finitely many of them",
			"finite(J)",
			BySets(
				tapsAreLegs,
				At(num_segment.FiniteBelowStrict, arg.TermAs[Nat]("C.legs")),
				At(finite_set.FiniteSubset.Inst[Nat](), J, arg.TermAs[Set[Nat]]("{j:num | j < C.legs}"))))
		I, enclosing := arg.UnpackAs[Prod[Real, Real]](
			At(
				plane_sector.SectorsWithinOne,
				arg.TermAs[Nat]("C.arity"),
				arg.TermAs[Fun[Nat, Prod[Real, Real]]]("C.sector")),
			"I")
		within := arg.Conjuncts(
			enclosing,
			"I has positive length",
			"and holds every sector of C")
		positiveLength, holdsSectors := within[0], within[1]
		a, below := arg.UnpackAs[Real](
			GroupPremises(
				cone_context.ConeLegsInPlane.Read(context),
				At(
					plane_sector.DepthSiteBelowPoints,
					I,
					arg.TermAs[Nat]("C.legs"),
					arg.TermAs[Fun2[Nat, Nat, Real]]("C.site"))),
			"a")
		arg.Take(a)
		c := arg.FixAs[Real]("c")
		low := arg.Assume()
		depth := arg.TermAs[Fun[Nat, Real]]("depth_site(c)")
		onAxis := At(plane_sector.DepthSiteInPlane, c)

		legsAbove := arg.Have(
			"from each separating tap the point (0, c) lies in the rear cone of I",
			"∀j:num. j ∈ J ⇒ j < C.legs ∧ (λk:num. depth_site(c, k) - C.site(j, k)) ∈ sector_rear_cone(I)",
			By(tapsAreLegs, below, low))
		agreeing := arg.Have(
			"two assignments of C that agree on the variables whose "+
				"sectors lie within I are one, every sector lying within I",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
					"∀i:num. i < C.arity ∧ sector_within(C.sector(i), I) ⇒ x(i) = y(i)",
				},
				Conclusion: "x = y",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				given := b.Conjuncts(
					b.Assume(),
					"x is an assignment of C",
					"so is y",
					"and they agree on the variables whose sectors lie within I")
				xIn, yIn, agreeWithin := given[0], given[1], given[2]
				everywhere := b.Have(
					"so they agree on every variable",
					"∀i:num. i ∈ {i:num | i < C.arity} ⇒ x(i) = y(i)",
					BySets(agreeWithin, holdsSectors))
				b.Show(
					"both are indexed functions over the variables of C",
					By(
						b.Unfolded(xIn, cone_context.ConeAssignmentsDef),
						b.Unfolded(yIn, cone_context.ConeAssignmentsDef),
						everywhere,
						indexed_functions.IndexedFunctionsExtensional.At(
							b.TermAs[Set[Nat]]("{i:num | i < C.arity}"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
							b.TermAs[Fun[Nat, Set[Nat]]]("C.alphabet"),
							x,
							y)))
			}))
		sameTaps := arg.Have(
			"so the separating labels depend only on the variables whose sectors lie within I",
			Statement{
				Binders: "∀j:num. ∀x y:(num → num).",
				Hypotheses: []string{
					"j ∈ J",
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
					"∀i:num. i < C.arity ∧ sector_within(C.sector(i), I) ⇒ x(i) = y(i)",
				},
				Conclusion: "l(j, x) = l(j, y)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				agree := b.Assume()
				b.Show(
					"the two assignments are one",
					By(agreeing.At(x, y), agree))
			}))
		readOff := arg.Have(
			"and g is read off them",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
					"∀j:num. j ∈ J ⇒ l(j, x) = l(j, y)",
				},
				Conclusion: "g(x) = g(y)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				same := b.Assume()
				b.Show(
					"the labels tell the two assignments apart",
					By(tapsSeparate.At(x, y), same))
			}))
		inC := arg.Have(
			"in C the tap of g at (0, c) is read off the separating taps, which stand above it",
			"cone_value(K, p, cone_tap(K, C, g, depth_site(c))) = cone_value(K, p, C)",
			By(
				At(ConeReadTapFree, K, ν, p, C, I, J, arg.TermAs[Fun[Nat, Nat]]("λj:num. j"), l, g, depth),
				functional,
				context,
				positiveLength,
				onAxis,
				finiteTaps,
				legsAbove,
				tapsRead,
				tapsFinite,
				sameTaps,
				readOff))

		inExtensions := arg.Have(
			"and in every extension of C, which keeps the separating taps on legs at the same sites",
			Statement{
				Binders:    "∀E:cone_context(A). ∀u:(num → num).",
				Hypotheses: []string{"cone_extension(K, ν, C, E, u)"},
				Conclusion: "cone_value(K, " +
					"    p, " +
					"    cone_tap(K, E, λx:(num → num). g(cone_assignment_pull(C.arity, u, x)), depth_site(c))) = " +
					"cone_value(K, p, E)",
			},
			Derive(func(b *Argument) {
				E := b.FixAs[ConeContext[A]]("E")
				u := b.FixAs[Fun[Nat, Nat]]("u")
				extension := b.Assume()
				contextE := cone_context.ConeExtensionContext.Read(extension)
				uKeeps := cone_context.ConeExtensionVariables.Read(extension)
				w, _, embedding := b.Unpack2(cone_context.ConeExtensionLegs.Read(extension), "w", "G")
				wSites := cone_context.ConeLegEmbeddingSites.Read(embedding)
				factorInK := cone_context.ConeLegEmbeddingFactorIn.Read(embedding)
				bodyOfE := cone_context.ConeLegEmbeddingBody.Read(embedding)
				isField := ultrametric_log_abs.LogAbsField.Read(
					tensor_functional.TensorFunctionalValuation.Read(functional))
				carriesE := b.Have(
					"on the leg w(j) a nonzero coefficient of E carries the separating label of the old part",
					Statement{
						Binders: "∀j:num. ∀x:(num → num). ∀y:(num → num → num).",
						Hypotheses: []string{
							"j ∈ J",
							"x ∈ cone_assignments(E)",
							"E.body(x).coeff(y) ≠ K.zero",
						},
						Conclusion: "y(w(j)) = l(j, cone_assignment_pull(C.arity, u, x))",
					},
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						x := e.FixAs[Fun[Nat, Nat]]("x")
						y := e.FixAs[Fun2[Nat, Nat, Nat]]("y")
						nonzero := e.Assume()
						oldNonzero := e.Have(
							"the coefficient of C at the old part is nonzero, E's being it times G",
							"C.body(cone_assignment_pull(C.arity, u, x)).coeff( "+
								"    λi:num. COND(i < C.legs, y(w(i)), λk:num. 0)) ≠ "+
								"K.zero",
							ByArith(isField, nonzero, bodyOfE.At(x, y), factorInK.At(x, y)))
						e.Show(
							"there the separating tap of C carries its label",
							By(
								oldNonzero,
								nonzero,
								tapsRead.At(
									j,
									e.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, u, x)"),
									e.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, y(w(i)), λk:num. 0)")),
								tapsAreLegs.At(j),
								At(cone_context.ConeExtensionPull, K, ν, C, E, u, x),
								extension))
					}))
				finiteE := b.Have(
					"on the leg w(j) E carries the finitely many labels of the leg j of C at the old part",
					"∀j:num. ∀x:(num → num). j ∈ J ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(w(j)))",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						x := e.FixAs[Fun[Nat, Nat]]("x")
						tapAt := e.Assume()
						old := e.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, u, x)")
						e.Show(
							"the labels of the leg j of C at the old part, an assignment of C",
							By(
								tapAt,
								tapsAreLegs.At(j),
								tapsFinite.At(j, old),
								bodyOfE.At(x, e.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0")),
								At(cone_context.ConeExtensionPull, K, ν, C, E, u, x),
								extension))
					}))
				samePart := b.Have(
					"assignments of E that agree on the variables whose sectors lie within I have one old part",
					Statement{
						Binders: "∀x y:(num → num).",
						Hypotheses: []string{
							"x ∈ cone_assignments(E)",
							"y ∈ cone_assignments(E)",
							"∀i:num. i < E.arity ∧ sector_within(E.sector(i), I) ⇒ x(i) = y(i)",
						},
						Conclusion: "cone_assignment_pull(C.arity, u, x) = cone_assignment_pull(C.arity, u, y)",
					},
					Derive(func(e *Argument) {
						e.FixAs[Fun[Nat, Nat]]("x")
						e.FixAs[Fun[Nat, Nat]]("y")
						agree := e.Assume()
						e.Show(
							"the old variables keep their sectors in E, and those lie within I",
							By(uKeeps, holdsSectors, agree, cone_context.ConeAssignmentPullDef))
					}))
				legsAboveE := b.Have(
					"from each leg w(j), at the site of the leg j of C, the point (0, c) lies in the rear cone of I",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j ∈ J"},
						Conclusion: "w(j) < E.legs ∧ (λk:num. depth_site(c, k) - E.site(w(j), k)) ∈ sector_rear_cone(I)",
					},
					By(wSites, tapsAreLegs, below, low))
				sameTapsE := b.Have(
					"the separating labels of the old part depend only on the variables whose sectors lie within I",
					Statement{
						Binders: "∀j:num. ∀x y:(num → num).",
						Hypotheses: []string{
							"j ∈ J",
							"x ∈ cone_assignments(E)",
							"y ∈ cone_assignments(E)",
							"∀i:num. i < E.arity ∧ sector_within(E.sector(i), I) ⇒ x(i) = y(i)",
						},
						Conclusion: "l(j, cone_assignment_pull(C.arity, u, x)) = l(j, cone_assignment_pull(C.arity, u, y))",
					},
					Derive(func(e *Argument) {
						e.FixAs[Nat]("j")
						x := e.FixAs[Fun[Nat, Nat]]("x")
						y := e.FixAs[Fun[Nat, Nat]]("y")
						agree := e.Assume()
						e.Show(
							"the two old parts are one",
							By(samePart.At(x, y), agree))
					}))
				readOffE := b.Have(
					"and g at the old part is read off them",
					Statement{
						Binders: "∀x y:(num → num).",
						Hypotheses: []string{
							"x ∈ cone_assignments(E)",
							"y ∈ cone_assignments(E)",
							"∀j:num. " +
								"    j ∈ J ⇒ l(j, cone_assignment_pull(C.arity, u, x)) = l(j, cone_assignment_pull(C.arity, u, y))",
						},
						Conclusion: "g(cone_assignment_pull(C.arity, u, x)) = g(cone_assignment_pull(C.arity, u, y))",
					},
					Derive(func(e *Argument) {
						x := e.FixAs[Fun[Nat, Nat]]("x")
						y := e.FixAs[Fun[Nat, Nat]]("y")
						same := e.Assume()
						e.Show(
							"the old parts are assignments of C, which the labels tell apart",
							By(
								tapsSeparate.At(
									e.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, u, x)"),
									e.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, u, y)")),
								same,
								At(cone_context.ConeExtensionPull, K, ν, C, E, u, x),
								At(cone_context.ConeExtensionPull, K, ν, C, E, u, y),
								extension))
					}))
				b.Show(
					"the tap of g at the old part is read off the legs w(j), which stand above (0, c)",
					By(
						At(
							ConeReadTapFree,
							K,
							ν,
							p,
							E,
							I,
							J,
							w,
							b.Term("λj:num. λx:(num → num). l(j, cone_assignment_pull(C.arity, u, x))"),
							b.Term("λx:(num → num). g(cone_assignment_pull(C.arity, u, x))"),
							depth),
						functional,
						contextE,
						positiveLength,
						onAxis,
						finiteTaps,
						legsAboveE,
						carriesE,
						finiteE,
						sameTapsE,
						readOffE))
			}))
		arg.Show(
			"the tap is free in C and in every extension of C",
			By(inC, inExtensions))
	}),
})}

// tapStructureFacts names the clauses a proof reads of a context with one more tap: that it is a
// context with the tapped value's finitely many labels and what a nonzero coefficient reads
// (cone_tap.ConeTapStructure), its fields (cone_tap.ConeTapFields) and its labels.
type tapStructureFacts struct {
	context     Fact // the tapped context is a context
	assignments Fact // on the assignments of the context it taps
	arity       Fact // of its arity
	variables   Fact // with its alphabets and sectors
	legs        Fact // with one more leg
	sites       Fact // standing at the tap's point, after the old legs at their sites
	labels      Fact // the body carries the old labels, then the labels of the value's values
	finite      Fact // which are finitely many
	nonzero     Fact // a nonzero coefficient restricts to one of the old body and reads the value
}

// tapStructureClauses reads the nine clauses of a context with one more tap apart.
func tapStructureClauses(a *Argument, tap Fact) tapStructureFacts {
	c := a.Conjuncts(
		tap,
		"the tapped context is a context",
		"on the assignments of the context it taps",
		"of its arity",
		"with its alphabets and sectors",
		"with one more leg",
		"standing at the tap's point",
		"carrying the old labels, then the labels of the value's values",
		"finitely many",
		"a nonzero coefficient restricting to one of the old body that reads the value")
	return tapStructureFacts{
		context:     c[0],
		assignments: c[1],
		arity:       c[2],
		variables:   c[3],
		legs:        c[4],
		sites:       c[5],
		labels:      c[6],
		finite:      c[7],
		nonzero:     c[8],
	}
}
