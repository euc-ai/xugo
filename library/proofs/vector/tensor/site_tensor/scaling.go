// scaling.go — a tensor scaled by an element of the ring: its labels and
// coefficients, a tensor on the sites of the tensor it scales, and, over an
// integral domain, nonzero with it when the element is not zero.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteScaleLabels — scaling keeps the labels.
var SiteScaleLabels = siteScaleLabelsThm{family.Add(registry.ProofEntry{
	Name: "SiteScaleLabels",
	Key:  "prop_34114c1ad3bb31e1",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀c:A. ∀T:site_tensor(A, B). site_scale(R, c, T).labels = T.labels",
		func(a *Argument, R *Expr[RingOps[A]], c *Expr[A], T *Expr[SiteTensor[A, B]]) {
			a.Show(
				"the scaled tensor is built on T's labels",
				By(SiteScaleDef, SiteLabelsDef))
		}),
})}

// SiteScaleCoeff — the coefficient of the scaled tensor at a choice of labels
// is c times T's there.
var SiteScaleCoeff = siteScaleCoeffThm{family.Add(registry.ProofEntry{
	Name: "SiteScaleCoeff",
	Key:  "prop_1d7bd48e4fe9bb2b",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀c:A. ∀T:site_tensor(A, B). ∀y:(B → num → num). "+
			"    site_scale(R, c, T).coeff(y) = c * T.coeff(y)",
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			c *Expr[A],
			T *Expr[SiteTensor[A, B]],
			y *Arrow2[B, Nat, Nat],
		) {
			a.Show(
				"the scaled tensor's coefficients are c times T's",
				By(SiteScaleDef, SiteCoeffDef))
		}),
})}

// SiteScaleOn — over a commutative ring, a tensor on J scaled by an element of
// the carrier is a tensor on J: it has T's labels, and its coefficient is c
// times T's, in the carrier at a choice of labels and c times zero, which is
// zero, at any other.
var SiteScaleOn = siteScaleOnThm{family.Add(registry.ProofEntry{
	Name:       "SiteScaleOn",
	Key:        "prop_e2c813b3ca079bf8",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀c:A.",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"c ∈ R.carrier",
		},
		Conclusion: "site_tensor_on(R, J, site_scale(R, c, T))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		c *Member[A, on.R],
		onT Fact,
	) {
		clauses := a.Unfolded(onT, SiteTensorOnDef)
		a.Show(
			"T's labels, and c times T's coefficients: in the "+
				"carrier at a choice of labels, c times zero elsewhere",
			Simp(Fwd(SiteScaleDef), Fwd(SiteTensorOnDef), Fwd(SiteLabelsDef), Fwd(SiteCoeffDef)),
			By(clauses, c, comm_ring.MulIn.Read(R), comm_ring.MulRightZeroOn.Read(R)))
	}),
})}

// SiteScaleNonzero — over an integral domain, a nonzero tensor on J scaled by
// a nonzero element of the carrier is nonzero: where T's coefficient is not
// zero, c times it is not zero either, both factors lying in the carrier.
var SiteScaleNonzero = siteScaleNonzeroThm{family.Add(registry.ProofEntry{
	Name:       "SiteScaleNonzero",
	Key:        "prop_fca2bc1c3286d566",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀c:A.",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_nonzero(R, T)",
			"c ∈ R.carrier",
			"c ≠ R.zero",
		},
		Conclusion: "site_nonzero(R, site_scale(R, c, T))",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		c *Member[A, on.R],
		onT, nonzero, cNonzero Fact,
	) {
		y, nonzeroAt := a.UnpackAs[Fun2[B, Nat, Nat]](a.Unfolded(nonzero, SiteNonzeroDef), "y")
		a.Do(Unfold(SiteNonzeroDef))
		a.Take(y)
		a.Show(
			"c times T's coefficient at y is not zero: both lie in the carrier and neither is zero",
			By(
				integral_domain.NoZeroDivisors.Read(R),
				c,
				cNonzero,
				nonzeroAt,
				OnCoeffIn.Read(integral_domain.Ring.Read(R)).At(J, T, y),
				onT))
	}),
})}
