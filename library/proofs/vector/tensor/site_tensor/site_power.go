package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/registry"
)

// SitePowerDef writes the monoid power for the tensor product and its unit.
var SitePowerDef = sitePowerDefThm{family.Define(registry.DefEntry{
	Name:  "SitePowerDef",
	Key:   "prop_b5f2c2a45899ee86",
	Deps:  []registry.EntryLike{SiteProductDef, SiteUnitDef},
	Const: "site_power",
	Type:  "ring_ops(A) → site_tensor(A, B) → num → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀T:site_tensor(A, B). ∀n:num. " +
			"    site_power(R, T, n) = monoid_pow(site_product(R), site_unit(R), T, n)",
	},
})}

// SitePowerClauses — the zeroth tensor power is the unit and each further power
// multiplies by the tensor once more.
var SitePowerClauses = sitePowerClausesThm{family.Add(registry.ProofEntry{
	Name: "SitePowerClauses",
	Key:  "prop_116ed65c4790c180",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀T:site_tensor(A, B). ∀n:num. "+
			"    site_power(R, T, 0) = site_unit(R) ∧ "+
			"    site_power(R, T, suc(n)) = site_product(R, T, site_power(R, T, n))",
		func(a *Argument, R *Expr[RingOps[A]], T *Expr[SiteTensor[A, B]], n *Expr[Nat]) {
			a.Show(
				"a tensor power is the monoid power under the tensor product, whose two clauses these are",
				Simp(Fwd(SitePowerDef), Fwd(comm_monoid.MonoidPowDef)),
				ByArith(Normalized))
		}),
})}

// SitePowerRestrictRing — restricting the scalar ring to a subset does not change
// tensor powers: the tensor product and the unit read only the ring's operations,
// which the restriction keeps.
var SitePowerRestrictRing = sitePowerRestrictRingThm{family.Add(registry.ProofEntry{
	Name: "SitePowerRestrictRing",
	Key:  "prop_52efe0d5770db775",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀K:set(A). ∀T:site_tensor(A, B). ∀n:num. "+
			"    site_power(restrict_ring(R, K), T, n) = site_power(R, T, n)",
		func(a *Argument, R *Expr[RingOps[A]], K *Expr[Set[A]], T *Expr[SiteTensor[A, B]], n *Expr[Nat]) {
			a.Do(Simp(Fwd(SitePowerDef)))
			product := a.Have(
				"the restricted ring has the same tensor product",
				"site_product⟨A:A, B:B⟩(restrict_ring(R, K)) = site_product(R)",
				Funext(),
				Simp(
					Fwd(SiteProductDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingMulDef)),
				StripQuant(),
				Refl())
			unit := a.Have(
				"the restricted ring has the same tensor unit",
				"site_unit⟨A:A, B:B⟩(restrict_ring(R, K)) = site_unit(R)",
				Simp(
					Fwd(SiteUnitDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingOneDef)),
				Refl())
			a.Show(
				"so the two monoid powers agree",
				By(Normalized, product, unit))
		}),
})}

// SitePowerOn — every power of a tensor on J is a tensor on J, since
// site_power is the monoid power for the site product and its unit.
var SitePowerOn = sitePowerOnThm{family.Add(registry.ProofEntry{
	Name:       "SitePowerOn",
	Key:        "prop_45d229d4c54cd0cd",
	Structural: true,
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders:    "∀J:set(B). ∀T:site_tensor(A, B). ∀n:num.",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "site_tensor_on(R, J, site_power(R, T, n))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R]) {
		a.Do(Simp(Fwd(SitePowerDef)), Cite(PowerOn.Read(R)))
	}),
})}

// SitePowerNonzero — over an integral domain every tensor power of a nonzero
// tensor on J is nonzero. Choose a word with a nonzero coefficient in T
// and apply the power law at that word.
var SitePowerNonzero = sitePowerNonzeroThm{family.Add(registry.ProofEntry{
	Name:       "SitePowerNonzero",
	Key:        "prop_beba897991887a07",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀n:num.",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_nonzero(R, T)",
		},
		Conclusion: "site_nonzero(R, site_power(R, T, n))",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		n *Expr[Nat],
		onT, nonzero Fact,
	) {
		y, atY := a.UnpackAs[Fun2[B, Nat, Nat]](a.Unfolded(nonzero, SiteNonzeroDef), "y")
		a.Show(
			"the nonzero coefficient at y gives a nonzero tensor at every power",
			Simp(Fwd(SitePowerDef)),
			By(onT, atY, PowerNonzero.Read(R).At(J, T, n, y)))
	}),
})}
