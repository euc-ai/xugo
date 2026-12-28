// point_support.go — the support function of a single point is its inner product with the
// direction.

package finite_polyhedra

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PointSupport — the support of the set {u} in the direction d is the inner product of u with d:
// the support of a finite nonempty set is attained at one of its points (SupportAttained), and u is
// the only point of {u}.
var PointSupport = pointSupportThm{family.Add(registry.ProofEntry{
	Name: "PointSupport",
	Key:  "prop_3dd4d1aa3d34f8b9",
	Build: family.Theorem(
		"∀u d:(num → real). plane_support({u}, d) = ⟪u, d⟫_2",
		func(a *Argument, u, d *Arrow[Nat, Real]) {
			a.Show(
				"the support is attained at a point of {u}, which is u",
				BySets(SupportAttained.At(a.TermAs[Set[Fun[Nat, Real]]]("{u}"), d), finite_set.FiniteSing.At(u)))
		}),
})}
