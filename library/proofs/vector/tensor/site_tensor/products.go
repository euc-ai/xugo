// products.go — the laws of the tensor product: what its coefficients are
// at the pairings of choices of its factors' labels; and the tensor powers
// of a tensor, tensors on J, nonzero with it, and with the powers of its
// label counts.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductCoeffPairing — where y takes a label of T and z a label of U at every
// site, the tensor product's coefficient at their pairing is T's at y times U's
// at z: the pairing passes the product's test, and its even and odd halves read
// y and z back.
var ProductCoeffPairing = productCoeffPairingThm{family.Add(registry.ProofEntry{
	Name: "ProductCoeffPairing",
	Key:  "prop_6b8302fb6ca88b60",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T U:site_tensor(A, B). ∀y z:(B → num → num).",
		Hypotheses: []string{
			"∀s:B. y(s) ∈ T.labels(s)",
			"∀s:B. z(s) ∈ U.labels(s)",
		},
		Conclusion: "site_product(R, T, U).coeff(λs:B. label_pair(y(s), z(s))) = T.coeff(y) * U.coeff(z)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, U *Expr[SiteTensor[A, B]],
		y, z *Arrow2[B, Nat, Nat],
		labelsT, labelsU Fact,
	) {
		a.Show(
			"the pairing passes the product's test, y and z giving a "+
				"label of each factor at every site, and its halves are y and z",
			Simp(Fwd(SiteProductDef), Fwd(SiteCoeffDef), Fwd(LabelPairEval)),
			By(labelsT, labelsU))
	}),
})}

// ProductNonzero — over an integral domain, where T is nonzero at y and U at
// z, their tensor product is nonzero at the pairing of y and z. A coefficient
// that does not vanish sits at a choice of labels, so y takes a label of T and
// z one of U at every site; the pairing then passes the product's test, its
// even and odd halves are y and z, and its coefficient is T's at y times U's
// at z: two nonzero members of the carrier, whose product a domain keeps
// nonzero.
var ProductNonzero = productNonzeroThm{family.Add(registry.ProofEntry{
	Name: "ProductNonzero",
	Key:  "prop_969a76bf524aeba6",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀y z:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"T.coeff(y) ≠ R.zero",
			"U.coeff(z) ≠ R.zero",
		},
		Conclusion: "site_product(R, T, U).coeff(λs:B. label_pair(y(s), z(s))) ≠ R.zero",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		y, z *Arrow2[B, Nat, Nat],
		onT, onU, nonzeroT, nonzeroU Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R") // the ring_ops term R, for the members bound at ring_ops
		coefficient := a.Have(
			"y and z take a label of each factor at every site, so the "+
				"product's coefficient at their pairing is T's at y times U's at z",
			"site_product(R, T, U).coeff(λs:B. label_pair(y(s), z(s))) = T.coeff(y) * U.coeff(z)",
			By(
				onT,
				onU,
				nonzeroT,
				nonzeroU,
				At(NonzeroAtLabels, ring, J, T, y),
				At(NonzeroAtLabels, ring, J, U, z),
				At(ProductCoeffPairing, ring, T, U, y, z)))
		a.Show(
			"both factors' coefficients are nonzero and lie in the carrier, and a domain has no zero divisors",
			By(
				integral_domain.NoZeroDivisors.Read(R),
				nonzeroT,
				nonzeroU,
				coefficient,
				onT,
				onU,
				OnCoeffIn.Read(integral_domain.Ring.Read(R))))
	}),
})}

// PowerOn — the tensor powers of a tensor on J are tensors on J. By
// induction on the exponent: the zeroth power is the unit, a tensor on J
// because J, the sites of T, is finite; the next power is the product of T
// with the power before it, two tensors on J.
var PowerOn = powerOnThm{family.Add(registry.ProofEntry{
	Name: "PowerOn",
	Key:  "prop_83492e6b4056a6cd",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀n:num.",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "site_tensor_on(R, J, monoid_pow(site_product(R), site_unit(R), T, n))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		n *Expr[Nat],
		onT Fact,
	) {
		a.Induct(n)
		a.Base(
			"the zeroth power is the unit, a tensor on J since J is finite, as T is a tensor on it",
			Simp(Fwd(comm_monoid.MonoidPowDef)),
			By(R, OnFinite.Read(onT), UnitOn))
		a.Step(
			"the next power is T times the power before it, both tensors on J",
			func(d *Argument, ih Fact) {
				d.Do(Simp(Fwd(comm_monoid.MonoidPowDef)), By(R, onT, ih, ProductOn))
			})
	}),
})}

// PowerNonzero — over an integral domain, every tensor power of a tensor on J
// that is nonzero somewhere is nonzero somewhere. By induction on the
// exponent: the zeroth power is the unit, whose coefficient at the labels
// λs. λk. 0 is one; where the power before is nonzero at z, the next power is
// T times it, two tensors on J, so nonzero at the pairing of y and z.
var PowerNonzero = powerNonzeroThm{family.Add(registry.ProofEntry{
	Name: "PowerNonzero",
	Key:  "prop_be8f491210326336",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀J:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀n:num. " +
			"∀y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"T.coeff(y) ≠ R.zero",
		},
		Conclusion: "site_nonzero(R, monoid_pow(site_product(R), site_unit(R), T, n))",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		n *Expr[Nat],
		y *Arrow2[B, Nat, Nat],
		onT, nonzero Fact,
	) {
		a.Induct(n)
		a.Base(
			"the zeroth power is the unit, nonzero at the labels λs. λk. 0",
			func(b *Argument) {
				b.Do(Simp(Fwd(SiteNonzeroDef)))
				b.Take(b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"))
				b.Show(
					"the unit's coefficient there is one, and one is not zero in a domain",
					Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(SiteUnitDef), Fwd(SiteCoeffDef)),
					By(integral_domain.OneNotZero.Read(R)))
			})
		a.Step(
			"where the power before is nonzero at z, the next is nonzero at the pairing of y and z",
			func(b *Argument, ih Fact) {
				z, nonzeroPower := b.UnpackAs[Fun2[B, Nat, Nat]](b.Unfolded(ih, SiteNonzeroDef), "z")
				b.Do(Simp(Fwd(SiteNonzeroDef)))
				b.Take(b.TermAs[Fun2[B, Nat, Nat]]("λs:B. label_pair(y(s), z(s))"))
				ring := b.TermAs[RingOps[A]]("R")
				power := b.TermAs[SiteTensor[A, B]]("monoid_pow(site_product(R), site_unit(R), T, n)")
				b.Show(
					"the next power is T times the power before it, both tensors on J and nonzero at y and z",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					By(
						integral_domain.Ring.Read(R),
						onT,
						nonzero,
						nonzeroPower,
						At(ProductNonzero, ring, J, T, power, y, z),
						At(PowerOn, ring, J, T, n)))
			})
	}),
})}

// PowerLabelsCard — where a tensor has finitely many labels at a site, its
// n-th tensor power has finitely many there too, as many as the n-th power of
// their number. By induction on the exponent: the zeroth power is the unit,
// whose one label at every site is λk. 0; the labels of the next power are the
// pairs of a label of T and one of the power before it, finitely many since
// both sets are finite, and as many as the product of their numbers.
var PowerLabelsCard = powerLabelsCardThm{family.Add(registry.ProofEntry{
	Name: "PowerLabelsCard",
	Key:  "prop_dff468f4777c346c",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T:site_tensor(A, B). ∀n:num. ∀s:B.",
		Hypotheses: []string{"finite(T.labels(s))"},
		Conclusion: "finite(monoid_pow(site_product(R), site_unit(R), T, n).labels(s)) ∧ " +
			"card(monoid_pow(site_product(R), site_unit(R), T, n).labels(s)) = card(T.labels(s)) ^ n",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[SiteTensor[A, B]],
		n *Expr[Nat],
		s *Expr[B],
		finite Fact,
	) {
		a.Induct(n)
		a.Base(
			"the zeroth power is the unit, whose labels at s are the one label λk. 0",
			Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(SiteUnitDef), Fwd(SiteLabelsDef)),
			By(Normalized, finite_set.FiniteSing, cardinality.CardSing, nat_arith.NatPow))
		a.Step(
			"the next power's labels at s pair a label of T with one of "+
				"the power before it, finitely many, the two numbers multiplied",
			func(b *Argument, ih Fact) {
				b.Do(
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					ByArith(finite, ih, finite_set.FiniteProductDependent, LabelPairsCard, nat_arith.NatPow))
			})
	}),
})}
