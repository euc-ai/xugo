// definitions.go — the chapter's definitional layer: the Euclidean norm
// and the distance it induces, at ℝ, the plane ℝ², which holds the origin,
// a second point and the multiples, the sums and the mixes of its points,
// each point determined by its two coordinates, and the operator norm of a
// map.
//
// Everything below the norm is the generic chapters read at the real
// ring: `dot⟨n⟩(real_add, real_mul, u, v)` is the fold of `u(i) · v(i)`
// over the active range. What ℝ adds is an order, and with it the
// square root: `vec_norm⟨n⟩(u)` is the root of the dot product of u with
// itself, which the chapter proves nonnegative.

package euclidean

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// VecNormDef — the Euclidean norm in dimension n.
var VecNormDef = vecNormDefThm{family.Define(registry.DefEntry{
	Name:     "VecNormDef",
	Key:      "prop_abfa09b4d33774d",
	Const:    "vec_norm",
	Type:     "num → (num → real) → real",
	Notation: "‖u‖_n",
	Dim:      "n",
	Equations: []string{
		"∀n:num. ∀u:(num → real). vec_norm⟨n⟩(u) = real_sqrt(dot⟨n⟩(real_add, real_mul, u, u))",
	},
})}

// VecDistDef — the Euclidean distance: the norm of the difference.
var VecDistDef = vecDistDefThm{family.Define(registry.DefEntry{
	Name:     "VecDistDef",
	Key:      "prop_e166b14c07d0fe1d",
	Const:    "vec_dist",
	Type:     "num → (num → real) → (num → real) → real",
	Overload: "dist",
	Dim:      "n",
	Equations: []string{
		"∀n:num. ∀u v:(num → real). vec_dist⟨n⟩(u, v) = vec_norm⟨n⟩(vec_sub(real_sub, u, v))",
	},
	Deps: []registry.EntryLike{VecNormDef},
})}

// VecPlaneDef — the plane ℝ², as the set of the real vectors of
// dimension 2. A membership in it reads, in every closer, as the
// vector's dimension.
var VecPlaneDef = vecPlaneDefThm{family.Define(registry.DefEntry{
	Name:           "VecPlaneDef",
	Key:            "prop_80ab9b64bd157a1d",
	Const:          "vec_plane",
	Type:           "set(num → real)",
	MembershipRead: true,
	Equations: []string{
		"vec_plane = {x:num → real | vec⟨2⟩(x)}",
	},
})}

// OriginInPlane — the origin, the sequence that is zero everywhere, is a
// point of the plane: it vanishes from the index two on.
var OriginInPlane = originInPlaneThm{family.Add(registry.ProofEntry{
	Name: "OriginInPlane",
	Key:  "prop_ae97e9f6b11b7598",
	Build: family.Theorem("(λk:num. &0) ∈ vec_plane", func(a *Argument) {
		a.Show(
			"the origin vanishes from the index two on",
			BySets(vec_space.VecDef))
	}),
})}

// PlaneTwoPoints — the plane has two distinct points: the origin and the
// first axis point, which vanishes from the index two on and is one at the
// index zero, where the origin is zero.
var PlaneTwoPoints = planeTwoPointsThm{family.Add(registry.ProofEntry{
	Name: "PlaneTwoPoints",
	Key:  "prop_5da57a3e651a8591",
	Build: family.Theorem("∃a b:(num → real). a ∈ vec_plane ∧ b ∈ vec_plane ∧ a ≠ b",
		func(arg *Argument) {
			axisPlane := arg.Have(
				"the first axis point lies in the plane: from the index two on it is zero",
				"(λk:num. COND(k = 0, &1, &0)) ∈ vec_plane",
				ByArith(vec_space.VecDef))
			apart := arg.Have(
				"the origin and the first axis point differ at the index zero",
				"(λk:num. &0) ≠ (λk:num. COND(k = 0, &1, &0))",
				Derive(func(b *Argument) {
					equal := b.SupposeNot()
					atZero := b.Have(
						"equal points agree at the index zero",
						"&0 = COND(0 = 0, &1, &0)",
						By(equal))
					b.Show(
						"but there one is zero and the other one",
						ByArith(atZero))
				}))
			arg.Take(arg.TermAs[Fun[Nat, Real]]("λk:num. &0"))
			arg.Take(arg.TermAs[Fun[Nat, Real]]("λk:num. COND(k = 0, &1, &0)"))
			arg.Show(
				"the origin and the first axis point",
				By(OriginInPlane, axisPlane, apart))
		}),
})}

// PlaneExtensionality — two points of the plane with the same two
// coordinates are equal: from the index two on both vanish.
var PlaneExtensionality = planeExtensionalityThm{family.Add(registry.ProofEntry{
	Name: "PlaneExtensionality",
	Key:  "prop_83500e1364f931de",
	Build: family.Theorem(Statement{
		Binders:    "∀u v:(num → real).",
		Hypotheses: []string{"u ∈ vec_plane", "v ∈ vec_plane", "u(0) = v(0)", "u(1) = v(1)"},
		Conclusion: "u = v",
	}, func(a *Argument, u, v *Arrow[Nat, Real], uPlane, vPlane, first, second Fact) {
		zero := a.TermAs[Real]("&0")
		two := a.TermAs[Nat]("2")
		places := a.Have(
			"an index is zero, one or at least two",
			"∀k:num. k = 0 ∨ k = 1 ∨ 2 ≤ k",
			ByArith())
		a.Show(
			"u and v agree at zero and at one, and from the index two on both vanish",
			Funext(),
			By(
				places,
				first,
				second,
				uPlane,
				vPlane,
				At(vec_space.VecDef, zero, two, u),
				At(vec_space.VecDef, zero, two, v)))
	}),
})}

// PlaneScale — a multiple of a point of the plane lies in the plane: the
// vectors of a dimension are closed under the scaling (vec_space.VecSmul),
// and a multiple of a vector is its multiple index by index.
var PlaneScale = planeScaleThm{family.Add(registry.ProofEntry{
	Name: "PlaneScale",
	Key:  "prop_9e6ad7cbbe9543d9",
	Build: family.Theorem(Statement{
		Binders:    "∀t:real. ∀v:(num → real).",
		Hypotheses: []string{"v ∈ vec_plane"},
		Conclusion: "(λk:num. t * v(k)) ∈ vec_plane",
	}, func(a *Argument, t *Expr[Real], v *Arrow[Nat, Real], inPlane Fact) {
		scaled := a.Have(
			"a multiple of a vector of dimension 2 is a vector of dimension 2",
			"vec⟨2⟩(t • v)",
			By(inPlane, vec_space.VecSmul.Read(real_ring.CommRing)))
		a.Show(
			"and t times v is its multiple index by index",
			By(a.Simplified(scaled, Fwd(vec_space.VecScalarMulDef))))
	}),
})}

// PlaneAdd — the sum of two points of the plane lies in the plane: the vectors of a dimension are
// closed under the sum (vec_space.VecAdd), and the sum of two vectors is their sum index by index.
var PlaneAdd = planeAddThm{family.Add(registry.ProofEntry{
	Name: "PlaneAdd",
	Key:  "prop_5b5ae7ae585e082f",
	Build: family.Theorem(Statement{
		Binders:    "∀u v:(num → real).",
		Hypotheses: []string{"u ∈ vec_plane", "v ∈ vec_plane"},
		Conclusion: "(λk:num. u(k) + v(k)) ∈ vec_plane",
	}, func(a *Argument, u, v *Arrow[Nat, Real], uIn, vIn Fact) {
		sum := a.Have(
			"the sum of two vectors of dimension 2 is a vector of dimension 2",
			"vec⟨2⟩(u + v)",
			By(uIn, vIn, vec_space.VecAdd.Read(real_ring.CommRing)))
		a.Show(
			"and the sum of u and v is their sum index by index",
			By(a.Simplified(sum, Fwd(vec_space.VecAddDef))))
	}),
})}

// PlaneMix — the mix (1 − a)·u + a·v of two points of the plane lies in the plane: the vectors of
// a dimension are closed under the scaling and the sum (vec_space.VecSmul, vec_space.VecAdd), and
// the mix of two vectors is their mix index by index.
var PlaneMix = planeMixThm{family.Add(registry.ProofEntry{
	Name: "PlaneMix",
	Key:  "prop_589dd9928d66328d",
	Build: family.Theorem(Statement{
		Binders:    "∀a:real. ∀u v:(num → real).",
		Hypotheses: []string{"u ∈ vec_plane", "v ∈ vec_plane"},
		Conclusion: "(λk:num. (&1 - a) * u(k) + a * v(k)) ∈ vec_plane",
	}, func(arg *Argument, a *Expr[Real], u, v *Arrow[Nat, Real], uIn, vIn Fact) {
		mix := arg.Have(
			"a multiple of a vector of dimension 2 is one, and so is the sum of two",
			"vec⟨2⟩((&1 - a) • u + a • v)",
			By(uIn, vIn, vec_space.VecSmul.Read(real_ring.CommRing), vec_space.VecAdd.Read(real_ring.CommRing)))
		arg.Show(
			"and the mix of u and v is their mix index by index",
			By(arg.Simplified(mix, Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef))))
	}),
})}

// VecOpNormDef — `vec_op_norm⟨n, m⟩(L)`, the operator norm: the supremum
// of the sizes in ℝᵐ of L's images of the n-vectors of norm at most 1.
// For a linear L that set holds ‖L(vec_zero)‖ and is bounded by the total
// size of L's images of the basis (LinearBasisEstimate), so the value is
// the least nonnegative B with ‖L(h)‖_m ≤ B·‖h‖_n on ℝⁿ
// (OpNormLessEqIff); for a map that stretches the unit ball unboundedly
// it is the supremum's unspecified value, and no law here speaks of it.
var VecOpNormDef = vecOpNormDefThm{family.Define(registry.DefEntry{
	Name:      "VecOpNormDef",
	Key:       "prop_ccd8e5e2042e2dd8",
	Const:     "vec_op_norm",
	Type:      "num → num → ((num → real) → (num → real)) → real",
	SourceDim: "n",
	TargetDim: "m",
	Equations: []string{
		"∀n m:num. ∀L:((num → real) → num → real). " +
			"    vec_op_norm⟨n, m⟩(L) = sup({‖L(u)‖_m | u:vec⟨n⟩(real) | ‖u‖_n ≤ &1})",
	},
	Deps: []registry.EntryLike{VecNormDef},
})}
