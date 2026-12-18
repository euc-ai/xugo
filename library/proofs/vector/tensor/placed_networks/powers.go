// powers.go — products, powers and renumbering at a fixed price: placed at
// sites, a tensor product of nonzero tensors costs the sum of its factors'
// prices placed alike, the n-th tensor power n times the placed tensor's price,
// and a nonzero tensor has a twin labelled by the first numbers at each index
// that costs what it costs wherever its indices are placed.

package placed_networks

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// PlacedProductPrice — over an integral domain, in a system of spectral prices
// on M, placing the indices of a tensor product of two nonzero tensors at sites
// of M gives a tensor whose price is the sum of the prices of the two factors
// placed the same way. The indices of I land at the sites image(p, I), and
// there the placed product and the product of the placed factors are
// restrictions of each other. Both have a nonzero coefficient: the
// product is nonzero at the pairing of a choice where T is nonzero and one where
// U is, a domain having no zero divisors, and placing keeps a nonzero
// coefficient; the placed factors are nonzero, and so is their product. A
// nonzero restriction costs at most what it restricts, so the two cost the
// same, and the product of the placed factors costs the sum of their prices.
var PlacedProductPrice = placedProductPriceThm{family.Add(registry.ProofEntry{
	Name: "PlacedProductPrice",
	Key:  "prop_a0cdfd469dae0eca",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀T U:site_tensor(A, num). " +
			"∀p:(num → B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, T)",
			"site_tensor_on(R, I, U)",
			"site_nonzero(R, T)",
			"site_nonzero(R, U)",
			"image(p, I) ⊆ M",
		},
		Conclusion: "H(«placedProduct») = H(site_group(R, T, p)) + H(site_group(R, U, p))",
		Abbrev: Abbrev{
			{Name: "placedProduct", Text: "site_group(R, site_product(R, T, U), p)"},
			{Name: "productOfPlaced", Text: "site_product(R, site_group(R, T, p), site_group(R, U, p))"},
		},
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		T, U *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		prices, twoSites, onT, onU, nonzeroT, nonzeroU, inside Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		ringOps := a.TermAs[module_record.RingOps[A]]("R")
		sites := a.TermAs[Set[B]]("image(p, I)")
		placedT := a.TermAs[site_tensor.SiteTensor[A, B]]("site_group(R, T, p)")
		placedU := a.TermAs[site_tensor.SiteTensor[A, B]]("site_group(R, U, p)")
		placedProduct := a.TermAs[site_tensor.SiteTensor[A, B]]("«placedProduct»")
		productOfPlaced := a.TermAs[site_tensor.SiteTensor[A, B]]("«productOfPlaced»")

		placed := a.Have(
			"placed at the sites, T and U are tensors on image(p, I)",
			"site_tensor_on(R, image(p, I), site_group(R, T, p)) ∧ "+
				"site_tensor_on(R, image(p, I), site_group(R, U, p))",
			By(
				onT,
				onU,
				Read(index_placement.GroupOn, ring).At(I, T, p),
				Read(index_placement.GroupOn, ring).At(I, U, p)))

		y, atY := a.UnpackAs[Fun2[Nat, Nat, Nat]](a.Unfolded(nonzeroT, site_tensor.SiteNonzeroDef), "y")
		z, atZ := a.UnpackAs[Fun2[Nat, Nat, Nat]](a.Unfolded(nonzeroU, site_tensor.SiteNonzeroDef), "z")
		placedNonzeroT := a.Have(
			"T is nonzero at y, so placed at the sites it has a nonzero coefficient",
			"site_nonzero(R, site_group(R, T, p))",
			By(
				site_tensor.OnOutside.Read(onT),
				site_tensor.OnOffChoiceZero.Read(onT),
				atY,
				At(index_placement.GroupNonzero, ringOps, I, T, p, y)))
		placedNonzeroU := a.Have(
			"U is nonzero at z, so placed at the sites it has a nonzero coefficient",
			"site_nonzero(R, site_group(R, U, p))",
			By(
				site_tensor.OnOutside.Read(onU),
				site_tensor.OnOffChoiceZero.Read(onU),
				atZ,
				At(index_placement.GroupNonzero, ringOps, I, U, p, z)))
		productOn := a.Have(
			"T ⊗ U is a tensor on I",
			"site_tensor_on(R, I, site_product(R, T, U))",
			By(onT, onU, Read(site_tensor.ProductOn, ring).At(I, T, U)))
		placedProductNonzero := a.Have(
			"T ⊗ U is nonzero at the pairing of y and z, a "+
				"domain having no zero divisors, and so is its placing",
			"site_nonzero(R, «placedProduct»)",
			By(
				onT,
				onU,
				atY,
				atZ,
				site_tensor.OnOutside.Read(productOn),
				site_tensor.OnOffChoiceZero.Read(productOn),
				Read(site_tensor.ProductNonzero, R).At(I, T, U, y, z),
				At(
					index_placement.GroupNonzero,
					ringOps,
					I,
					a.TermAs[site_tensor.SiteTensor[A, Nat]]("site_product(R, T, U)"),
					p,
					a.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. label_pair(y(s), z(s))"))))
		productOfPlacedNonzero := a.Have(
			"the placed factors are nonzero at some u and v, so "+
				"their product is nonzero at the pairing of u and v",
			"site_nonzero(R, «productOfPlaced»)",
			Derive(func(b *Argument) {
				u, atU := b.UnpackAs[Fun2[B, Nat, Nat]](b.Unfolded(placedNonzeroT, site_tensor.SiteNonzeroDef), "u")
				v, atV := b.UnpackAs[Fun2[B, Nat, Nat]](b.Unfolded(placedNonzeroU, site_tensor.SiteNonzeroDef), "v")
				b.Show(
					"the placed factors are tensors on image(p, I), and a domain has no zero divisors",
					By(
						atU,
						atV,
						placed,
						site_tensor.SiteNonzeroDef,
						Read(site_tensor.ProductNonzero, R).At(sites, placedT, placedU, u, v)))
			}))

		samePrice := a.Have(
			"the placed product and the product of the placed factors restrict "+
				"to each other on image(p, I), both nonzero: they cost the same",
			"H(«placedProduct») = H(«productOfPlaced»)",
			By(
				prices,
				inside,
				twoSites,
				onT,
				onU,
				placedProductNonzero,
				productOfPlacedNonzero,
				Read(index_placement.GroupProduct, ring).At(I, T, U, p),
				Read(spectral_prices.PriceMutualRestriction, ring).At(M, H, sites, placedProduct, productOfPlaced)))
		a.Show(
			"the placed factors are nonzero tensors on the sites "+
				"image(p, I): their product costs the sum of their prices",
			By(
				samePrice,
				prices,
				inside,
				twoSites,
				placed,
				placedNonzeroT,
				placedNonzeroU,
				Read(spectral_prices.PriceProduct, R).At(M, H, sites, placedT, placedU)))
	}),
})}

// PlacedPowerPrice — over an integral domain, in a system of spectral prices
// on M, placing the indices of the n-th tensor power of a nonzero tensor at
// sites of M gives a tensor whose price is n times the price of the tensor
// placed the same way. By induction on the exponent: the zeroth power is the
// unit, which placed is the unit again and costs nothing. The next power is
// the product of T with the power before it, both nonzero tensors on I, so
// placed it costs the price of T placed plus that of the power before it, n
// times the price of T placed by the induction hypothesis.
var PlacedPowerPrice = placedPowerPriceThm{family.Add(registry.ProofEntry{
	Name: "PlacedPowerPrice",
	Key:  "prop_f8dabc0f7454de0",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀n:num.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
			"image(p, I) ⊆ M",
		},
		Conclusion: "H(site_group(R, «power», p)) = &n * H(site_group(R, T, p))",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		T *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		n *Expr[Nat],
		prices, twoSites, onT, nonzero, inside Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		a.Induct(n)
		a.Base(
			"the zeroth power is the unit, which placed is the unit again and costs nothing",
			Simp(Fwd(comm_monoid.MonoidPowDef)),
			ByArith(
				prices,
				twoSites,
				index_placement.GroupUnit,
				Read(spectral_prices.PriceUnit, ring).At(M, H)))
		a.Step(
			"the next power is T times the power before it, "+
				"and placed it costs the price of T placed once more",
			func(b *Argument, ih Fact) {
				powerNonzero := b.Have(
					"T is nonzero somewhere, and so is its power",
					"site_nonzero(R, «power»)",
					By(onT, nonzero, site_tensor.SiteNonzeroDef, Read(site_tensor.PowerNonzero, R).At(I, T, n)))
				product := b.Have(
					"T and its power are nonzero tensors on I: their "+
						"product placed costs the sum of their prices placed",
					"H(site_group(R, site_product(R, T, «power»), p)) = "+
						"H(site_group(R, T, p)) + H(site_group(R, «power», p))",
					By(
						prices,
						twoSites,
						onT,
						nonzero,
						powerNonzero,
						inside,
						Read(PlacedProductPrice, R),
						Read(site_tensor.PowerOn, ring).At(I, T, n)))
				b.Show(
					"the power before it costs n times the price of T placed, so the next costs n + 1 times it",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					ByArith(product, ih))
			})
	}),
})}

// PlacedNumbering — in a system of spectral prices on a set M of at least two
// sites, a nonzero tensor V on the indices I has a twin U whose labels at each
// index of I are the numbers below the count of V's labels there; U is nonzero
// too, and placed at sites of M it costs what V costs placed the same way.
// Renumbering the labels gives U with V a restriction of U and U a restriction
// of V on I, and a tensor with a nonzero restriction is nonzero. Placed by p,
// the two restrict to each other on the sites image(p, I), both nonzero, so
// they cost the same.
var PlacedNumbering = placedNumberingThm{family.Add(registry.ProofEntry{
	Name: "PlacedNumbering",
	Key:  "prop_535918f016ca2324",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, V)",
			"site_nonzero(R, V)",
		},
		Conclusion: "∃U:site_tensor(A, num). " +
			"    site_tensor_on(R, I, U) ∧ " +
			"    site_nonzero(R, U) ∧ " +
			"    (∀i:num. i ∈ I ⇒ U.labels(i) = number_labels(card(V.labels(i)))) ∧ " +
			"    (∀p:(num → B). image(p, I) ⊆ M ⇒ H(site_group(R, U, p)) = H(site_group(R, V, p)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		prices, twoSites, onV, nonzeroV Fact,
	) {
		ringOps := a.TermAs[module_record.RingOps[A]]("R")
		U, numbered := a.UnpackAs[site_tensor.SiteTensor[A, Nat]](
			GroupPremises(onV, Read(site_tensor.LabelNumbering, R).At(I, V)), "U")
		twin := a.Conjuncts(
			numbered,
			"U is a tensor on I",
			"its labels at each index of I are the numbers below the count of V's",
			"V is a restriction of U",
			"and U is a restriction of V")
		nonzeroU := a.Have(
			"V is nonzero and a restriction of U, so U is nonzero",
			"site_nonzero(R, U)",
			By(twin[2], nonzeroV, site_tensor.RestrictionNonzero.Read(R).At(I, V, U)))
		samePrice := a.Have(
			"placed by any p into M, U and V cost the same",
			"∀p:(num → B). image(p, I) ⊆ M ⇒ H(site_group(R, U, p)) = H(site_group(R, V, p))",
			Derive(func(b *Argument) {
				p := b.FixAs[Fun[Nat, B]]("p")
				inside := b.Assume()
				y, atY := b.UnpackAs[Fun2[Nat, Nat, Nat]](b.Unfolded(nonzeroV, site_tensor.SiteNonzeroDef), "y")
				z, atZ := b.UnpackAs[Fun2[Nat, Nat, Nat]](b.Unfolded(nonzeroU, site_tensor.SiteNonzeroDef), "z")
				sites := b.TermAs[Set[B]]("image(p, I)")
				placedU := b.TermAs[site_tensor.SiteTensor[A, B]]("site_group(R, U, p)")
				placedV := b.TermAs[site_tensor.SiteTensor[A, B]]("site_group(R, V, p)")
				b.Show(
					"placed, U and V are nonzero and restrict to each "+
						"other on the sites image(p, I): they cost the same",
					By(
						prices,
						twoSites,
						inside,
						site_tensor.OnOutside.Read(twin[0]),
						site_tensor.OnOffChoiceZero.Read(twin[0]),
						site_tensor.OnOutside.Read(onV),
						site_tensor.OnOffChoiceZero.Read(onV),
						atY,
						atZ,
						twin[2],
						twin[3],
						At(index_placement.GroupNonzero, ringOps, I, V, p, y),
						At(index_placement.GroupNonzero, ringOps, I, U, p, z),
						Read(index_placement.GroupRestriction, R).At(I, V, U, p),
						Read(index_placement.GroupRestriction, R).At(I, U, V, p),
						Read(spectral_prices.PriceMutualRestriction, R).At(M, H, sites, placedU, placedV)))
			}))
		a.Take(U)
		a.Show(
			"U is a nonzero tensor on I, numbered at each index, and costs what V costs wherever placed",
			By(twin[0], nonzeroU, twin[1], samePrice))
	}),
})}
