// definitions.go — the chapter's definitional layer: the quarter turns of
// the plane and a functional read after them, by which a sector of slopes
// names an arc anywhere on the circle; the conditions on a family of
// capacities on the arcs of the circle that determine it; and the probe that
// reads a function of the momentum against the vertical query expressions.

package momentum_profile

import (
	"github.com/euc-ai/xugo/library/registry"
)

// PlaneTurnDef — the point v after k quarter turns of the plane about the
// origin: one quarter turn sends (x, y) to (−y, x) and keeps every further
// coordinate.
var PlaneTurnDef = planeTurnDefThm{family.Define(registry.DefEntry{
	Name:  "PlaneTurnDef",
	Key:   "prop_52bc6538853ffdb",
	Const: "plane_turn",
	Type:  "num → (num → real) → num → real",
	Equations: []string{
		"∀v:(num → real). plane_turn(0, v) = v",
		"∀k:num. ∀v:(num → real). " +
			"    plane_turn(suc(k), v) = " +
			"    λi:num. " +
			"        COND(i = 0, -plane_turn(k, v, 1), COND(i = 1, plane_turn(k, v, 0), plane_turn(k, v, i)))",
	},
	Reading: "It is a linear bijection of the points, of period four, that keeps the " +
		"plane, the lengths and the square of every radius about the origin. The direction " +
		"of slope s > 0 is carried by one quarter turn to the direction of slope −1 / s.",
})}

// PriceTurnDef — the functional p read after k quarter turns of the plane:
// its value at a tensor is the value of p at the tensor with every site
// turned back by k quarter turns.
var PriceTurnDef = priceTurnDefThm{family.Define(registry.DefEntry{
	Name:  "PriceTurnDef",
	Key:   "prop_ed8db78aafcef8d8",
	Const: "price_turn",
	Type:  "num → (site_tensor(A, num → real) → real) → site_tensor(A, num → real) → real",
	Equations: []string{
		"∀k:num. ∀p:(site_tensor(A, num → real) → real). " +
			"    price_turn(k, p) = " +
			"    λT:site_tensor(A, num → real). " +
			"        p(site_tensor_of(λs:(num → real). T.labels(plane_turn(k, s)), " +
			"                λy:((num → real) → num → num). " +
			"                    T.coeff(λs:(num → real). y(plane_turn(3 * k, s)))))",
	},
	Deps: []registry.EntryLike{PlaneTurnDef},
	Reading: "A tensor placed at the sites plane_turn(k, a) is valued as p values it at the sites " +
		"a. So a sector of slopes, read by price_turn(k, p), is the arc of the circle that k quarter " +
		"turns carry to that sector: with k < 4 and the slopes between −1 and 1 these are the four " +
		"quarter arcs of the circle, and every arc within a half circle about an axis is a sector for " +
		"some k. The values of p at the sites A and B are read at plane_turn(k, A) and plane_turn(k, B).",
})}

// AngularCapacityFamilyDef — F is a family of capacities on the arcs of the
// circle at the score s: for every arc from the angle θ₁ to the angle θ₂,
// shorter than a half circle, F(θ₁, θ₂) is a continuous function of the
// points of the plane with values at least zero, which does not decrease when
// the point moves forward in every direction of the arc and adds when the arc
// is cut in two; and over every cut of the whole circle into such arcs the
// values at a point sum to the bound for sending powers over the length of
// the point at the score s.
var AngularCapacityFamilyDef = angularCapacityFamilyDefThm{family.Define(registry.DefEntry{
	Name:  "AngularCapacityFamilyDef",
	Key:   "prop_2c00943e22819492",
	Const: "angular_capacity_family",
	Type:  "real → (real → real → (num → real) → real) → bool",
	Equations: []string{
		"∀s:real. ∀F:(real → real → (num → real) → real). " +
			"    angular_capacity_family(s, F) ⇔ " +
			"    (∀θ₁ θ₂:real. " +
			"        θ₁ < θ₂ ∧ θ₂ < θ₁ + π ⇒ " +
			"        (∀v:(num → real). v ∈ vec_plane ⇒ &0 ≤ F(θ₁, θ₂, v)) ∧ " +
			"        (∀v:(num → real). ∀e:real. " +
			"            v ∈ vec_plane ∧ &0 < e ⇒ " +
			"            ∃δ:real. " +
			"                &0 < δ ∧ " +
			"                (∀w:(num → real). " +
			"                    w ∈ vec_plane ∧ dist⟨2⟩(w, v) < δ ⇒ |F(θ₁, θ₂, w) - F(θ₁, θ₂, v)| < e)) ∧ " +
			"        (∀v w:(num → real). " +
			"            v ∈ vec_plane ∧ " +
			"            w ∈ vec_plane ∧ " +
			"            (∀φ:real. " +
			"                θ₁ ≤ φ ∧ φ ≤ θ₂ ⇒ " +
			"                cos(φ) * v(0) + sin(φ) * v(1) ≤ cos(φ) * w(0) + sin(φ) * w(1)) ⇒ " +
			"            F(θ₁, θ₂, v) ≤ F(θ₁, θ₂, w)) ∧ " +
			"        (∀θ:real. ∀v:(num → real). " +
			"            θ₁ < θ ∧ θ < θ₂ ∧ v ∈ vec_plane ⇒ F(θ₁, θ₂, v) = F(θ₁, θ, v) + F(θ, θ₂, v))) ∧ " +
			"    (∀n:num. ∀c:(num → real). ∀v:(num → real). " +
			"        v ∈ vec_plane ∧ " +
			"        c(n) = c(0) + &2 * π ∧ " +
			"        (∀j:num. j < n ⇒ c(j) < c(suc(j)) ∧ c(suc(j)) < c(j) + π) ⇒ " +
			"        Σ_{j<n} F(c(j), c(suc(j)), v) = power_send_bound(‖v‖_2, s))",
	},
	Reading: "An arc is given by its two angles, measured from the first axis, so the direction " +
		"at the angle φ is (cos φ, sin φ). The family is not asked to have the period of the circle " +
		"in its angles: a cut of the circle starts at any angle c(0) and ends one turn later.",
})}

// VerticalProfileProbeDef — W reads the function f of the momentum against
// the vertical query expressions at the floor a on the sector I: W is a probe
// of the system on its rings with the port sector I, and for every vertical
// query expression at that floor the directed defects between it and W are
// the integrals, against the capacity measure, of the positive parts of the
// differences of its function and f.
var VerticalProfileProbeDef = verticalProfileProbeDefThm{family.Define(registry.DefEntry{
	Name:  "VerticalProfileProbeDef",
	Key:   "prop_390c36393efaeaac",
	Const: "vertical_profile_probe",
	Type: "window_system(D) → " +
		"prod(real, real) → " +
		"real → " +
		"((num → real) → real) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀W:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    vertical_profile_probe(S, I, a, f, W) ⇔ " +
			"    window_probe_on(S, I, W) ∧ " +
			"    (∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    ∀g:((num → real) → real). " +
			"        vertical_query_expression(S, I, a, F, g) ⇒ " +
			"        ultra_equal(S.filter, " +
			"            window_defect(S, F, W), " +
			"            λi:D. capacity_integral(I, λξ:(num → real). max(g(ξ) - f(ξ), &0))) ∧ " +
			"        ultra_equal(S.filter, " +
			"            window_defect(S, W, F), " +
			"            λi:D. capacity_integral(I, λξ:(num → real). max(f(ξ) - g(ξ), &0))))",
	},
	Reading: "So the distance of W from each expression is the distance in the mean of f " +
		"from the function of the expression. For a radial profile that does not decrease with " +
		"the radius the expressions are dense, and the condition determines W up to equality " +
		"of classes; the probe of every profile in a family of profile probes satisfies it.",
})}
