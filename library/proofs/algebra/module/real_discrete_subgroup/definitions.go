// definitions.go — a discrete subgroup of ℝʳ, the real sequences read as
// vectors of ℝʳ by vanishing from r on.

package real_discrete_subgroup

import (
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

var RealDiscreteSubgroupDef = realDiscreteSubgroupDefThm{family.Define(registry.DefEntry{
	Name: "RealDiscreteSubgroupDef",
	Key:  "prop_2eccd98b16dbe77a",
	Reading: "L is a discrete subgroup of ℝʳ: it holds 0 and the difference of any two " +
		"of its points, its points vanish from r on, and every box holds finitely many of them.",
	Const: "real_discrete_subgroup",
	Type:  "num → set(num → real) → bool",
	Equations: []string{
		"∀r:num. ∀L:set(num → real). " +
			"    real_discrete_subgroup(r, L) ⇔ " +
			"    (λi:num. real_of_num(0)) ∈ L ∧ " +
			"    (∀x y:num → real. x ∈ L ∧ y ∈ L ⇒ (λi:num. x(i) - y(i)) ∈ L) ∧ " +
			"    (∀x:num → real. ∀i:num. x ∈ L ∧ r ≤ i ⇒ x(i) = &0) ∧ " +
			"    (∀ρ:real. finite({x:num → real | x ∈ L ∧ (∀i:num. i < r ⇒ |x(i)| ≤ ρ)}))",
	},
})}
