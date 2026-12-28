// restricted_ring.go — the operations on tensors over a ring restricted to a
// subset of its carrier: restriction keeps the ring's operations and changes
// only its carrier, which none of them reads, so each is the operation over
// the ring itself.

package site_tensor

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// RestrictRingOperations — over a ring restricted to a subset C of its carrier, the unit tensor,
// the tensor product, the direct sum, the sum, the diagonals and the maps at a site are those
// over the ring, and a tensor is nonzero over the one exactly when it is over the other: each
// reads only the ring's addition, zero, one and multiplication, which the restriction keeps.
var RestrictRingOperations = restrictRingOperationsThm{family.Add(registry.ProofEntry{
	Name: "RestrictRingOperations",
	Key:  "prop_f904043e31f06031",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀C:set(A).",
		Conclusion: "site_unit⟨A:A, B:B⟩(restrict_ring(R, C)) = site_unit(R) ∧ " +
			"(∀T U:site_tensor(A, B). site_product(restrict_ring(R, C), T, U) = site_product(R, T, U)) ∧ " +
			"(∀J:set(B). ∀T U:site_tensor(A, B). " +
			"    site_direct_sum(restrict_ring(R, C), J, T, U) = site_direct_sum(R, J, T, U)) ∧ " +
			"(∀T U:site_tensor(A, B). site_sum(restrict_ring(R, C), T, U) = site_sum(R, T, U)) ∧ " +
			"(∀J:set(B). ∀L:set(num → num). " +
			"    site_diagonal(restrict_ring(R, C), J, L) = site_diagonal(R, J, L)) ∧ " +
			"(∀s:B. ∀L:set(num → num). ∀M:((num → num) → (num → num) → A). ∀T:site_tensor(A, B). " +
			"    site_map(restrict_ring(R, C), s, L, M, T) = site_map(R, s, L, M, T)) ∧ " +
			"(∀T:site_tensor(A, B). site_nonzero(restrict_ring(R, C), T) ⇔ site_nonzero(R, T))",
	}, func(a *Argument, R *Expr[RingOps[A]], C *Expr[Set[A]]) {
		a.Show(
			"each operation reads only the ring's operations, which the restriction keeps",
			SplitConjAll(
				Case(
					"the unit reads one and zero",
					Simp(
						Fwd(SiteUnitDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(module_record.RingZeroDef),
						Fwd(module_record.RingOneDef)),
					Refl()),
				Case(
					"the product reads multiplication and zero",
					Simp(
						Fwd(SiteProductDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(module_record.RingZeroDef),
						Fwd(module_record.RingMulDef)),
					StripQuant(),
					Refl()),
				Case(
					"the direct sum reads zero",
					Simp(Fwd(SiteDirectSumDef), Fwd(module_record.RestrictRingDef), Fwd(module_record.RingZeroDef)),
					StripQuant(),
					Refl()),
				Case(
					"the sum reads addition",
					Simp(Fwd(SiteSumDef), Fwd(module_record.RestrictRingDef), Fwd(module_record.RingAddDef)),
					StripQuant(),
					Refl()),
				Case(
					"a diagonal reads one and zero",
					Simp(
						Fwd(SiteDiagonalDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(module_record.RingOneDef),
						Fwd(module_record.RingZeroDef)),
					StripQuant(),
					Refl()),
				Case(
					"a map at a site reads addition, zero and multiplication",
					Simp(
						Fwd(SiteMapDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(module_record.RingAddDef),
						Fwd(module_record.RingZeroDef),
						Fwd(module_record.RingMulDef)),
					StripQuant(),
					Refl()),
				Case(
					"a nonzero tensor has a coefficient other than zero",
					Simp(Fwd(SiteNonzeroDef), Fwd(module_record.RestrictRingDef), Fwd(module_record.RingZeroDef)),
					Basic())))
	}),
})}
