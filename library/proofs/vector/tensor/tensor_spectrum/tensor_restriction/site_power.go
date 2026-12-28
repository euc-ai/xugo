package tensor_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SpectralPowerValue — a spectral point is multiplicative on tensor powers: its
// value at the n-th power of a tensor on the sites is the n-th power of its value.
var SpectralPowerValue = spectralPowerValueThm{family.Add(registry.ProofEntry{
	Name: "SpectralPowerValue",
	Key:  "prop_f1dc141a168b009f",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀f:(site_tensor(A, B) → real). " +
			"∀T:site_tensor(A, B). " +
			"∀n:num.",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"asymptotic_spectrum(R, J, f)",
		},
		Conclusion: "f(site_power(R, T, n)) = f(T) ^ n",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		f *Arrow[SiteTensor[A, B], Real],
		T *Expr[SiteTensor[A, B]],
		onT, spectrum Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		a.Show(
			"by induction on the exponent",
			ByInduction(peano.Induction,
				Case(
					"the zeroth power is the unit, where f is one",
					By(
						Normalized,
						spectrum,
						site_tensor.SitePowerClauses.At(ring, T, a.TermAs[Nat]("0")),
						real_pow.Pow,
						asymptotic_spectrum.SpectralUnit.At(ring, J, f))),
				Case(
					"the next power multiplies by T, where f is multiplicative",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						previous := b.Assume()
						powerOn := b.Have(
							"the previous power is a tensor on J",
							"site_tensor_on(R, J, site_power(R, T, n))",
							ByStructure(R, onT))
						next := b.Have(
							"f multiplies across the product with T",
							"f(site_power(R, T, suc(n))) = f(T) * f(site_power(R, T, n))",
							By(
								spectrum,
								onT,
								powerOn,
								site_tensor.SitePowerClauses.At(ring, T, n),
								asymptotic_spectrum.SpectralProduct.At(
									ring,
									J,
									f,
									T,
									b.TermAs[SiteTensor[A, B]]("site_power(R, T, n)"))))
						b.Show(
							"so the value at the next power is the next power of the value",
							By(Normalized, previous, next, real_pow.Pow))
					}))))
	}),
})}

// PowerPreservesRestriction — on finitely many sites, a restriction between two
// tensors gives a restriction between their n-th powers: restrictions multiply.
var PowerPreservesRestriction = powerPreservesRestrictionThm{family.Add(registry.ProofEntry{
	Name:       "PowerPreservesRestriction",
	Key:        "prop_4f658fd6d9cb6093",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀n:num.",
		Hypotheses: []string{
			"finite(J)",
			"site_restriction(R, J, T, U)",
		},
		Conclusion: "site_restriction(R, J, site_power(R, T, n), site_power(R, U, n))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		finiteJ, restriction Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		a.Show(
			"by induction on the exponent",
			ByInduction(peano.Induction,
				Case(
					"both zeroth powers are the unit, which restricts to itself",
					Derive(func(b *Argument) {
						unit := b.Have(
							"the unit is a tensor on J, so it restricts to itself",
							"site_restriction(R, J, site_unit(R), site_unit(R))",
							ByStructure(R, finiteJ, site_tensor.UnitOn.Read(R).At(J)))
						b.Show(
							"the zeroth powers are that unit",
							By(
								Normalized,
								unit,
								site_tensor.SitePowerClauses.At(ring, T, b.TermAs[Nat]("0")),
								site_tensor.SitePowerClauses.At(ring, U, b.TermAs[Nat]("0"))))
					})),
				Case(
					"the next powers multiply the restriction by one more copy of it",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						previous := b.Assume()
						product := b.Have(
							"the product of the two restrictions is a restriction",
							"site_restriction(R, "+
								"    J, "+
								"    site_product(R, T, site_power(R, T, n)), "+
								"    site_product(R, U, site_power(R, U, n)))",
							ByStructure(R, restriction, previous))
						b.Show(
							"the next powers are those products",
							By(
								Normalized,
								product,
								site_tensor.SitePowerClauses.At(ring, T, n),
								site_tensor.SitePowerClauses.At(ring, U, n)))
					}))))
	}),
})}
