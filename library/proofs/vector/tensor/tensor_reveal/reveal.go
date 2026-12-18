// reveal.go — the reveal bound: copying a signal onto the larger set T raises the price by at most
// the gain in diversity times log₂ of the alphabet size.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

// Reveal bounds the price of making a signal readable at additional sites.
// The powered comparison borrows a shared diagonal on T and returns one on S.
// A polynomial degeneration gives the finite-power inequality, and the fixed
// excess in the borrowed alphabet disappears in the price bound.
var Reveal = revealThm{family.Add(registry.ProofEntry{
	Name: "Reveal",
	Key:  "prop_2a8849f6ace6d0fa",
	Reading: "Revealing a d-valued signal from a nonempty set S to a finite " +
		"superset T costs at most the increase in shared-bit diversity times log₂ d.",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀S T:set(num → real).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, vec_plane, H)",
			"centered_labels(E, V)",
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ vec_plane",
			"decodes_signal(E, V, z, S)",
			"S ⊆ T",
			"finite(T)",
			"T ⊆ vec_plane",
		},
		Conclusion: "signal_price(R, H, E, signal_copy(E, V, z, T)) - signal_price(R, H, E, V) ≤ " +
			"(price_diversity(R, H, T) - price_diversity(R, H, S)) * log(&card(image(z, E))) / log(&2)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		arithmetic := affineQuadraticSelection(ctx)
		curve := revealSelectedCurve(ctx, arithmetic)
		comparison := revealPoweredComparison(ctx, curve)
		return revealPriceBound(ctx, headline, comparison)
	}),
})}

// revealCommonSites gathers the copied sites and the sites where an original row has a nonzero
// label into the common site set J: a finite set of the plane on which both label tensors are
// nonzero tensors, holding an old site and a newly copied one.
func revealCommonSites(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀S T:set(num → real).",
		Hypotheses: []string{
			"centered_labels(E, V)",
			"S ≠ ∅",
			"S ⊆ T",
			"finite(T)",
			"T ⊆ vec_plane",
			"S ≠ T",
		},
		Conclusion: "∃J:set(num → real). " +
			"    finite(J) ∧ " +
			"    J ⊆ vec_plane ∧ " +
			"    S ⊆ J ∧ " +
			"    T ⊆ J ∧ " +
			"    (∃x y:(num → real). x ∈ J ∧ y ∈ J ∧ x ≠ y) ∧ " +
			"    site_tensor_on(R, J, label_tensor(R, E, V)) ∧ " +
			"    site_nonzero(R, label_tensor(R, E, V)) ∧ " +
			"    site_tensor_on(R, J, «copiedTensor») ∧ " +
			"    site_nonzero(R, «copiedTensor»)",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		E *Expr[Set[Nat]],
		V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		z *Arrow[Nat, B],
		S, T *Expr[Set[Fun[Nat, Real]]],
		centered, inhabitedS, copiedSites, finiteT, planeT, moreSites Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		commutative := integral_domain.Ring.Read(R)
		oneNonzero := integral_domain.OneNotZero.Read(R)
		copied := a.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Nat]]("signal_copy(E, V, z, T)")
		support := a.TermAs[Set[Fun[Nat, Real]]]("«originalSupport»")
		centeredData := a.Conjuncts(
			a.Unfolded(centered, CenteredLabelsDef),
			"the row set is finite",
			"the row set is nonempty",
			"the support of the original rows is finite",
			"rows have zero labels outside the plane",
			"the original rows are distinguished at the origin")
		supportInPlane := a.Have(
			"every site carrying a nonzero original label lies in the plane",
			"«originalSupport» ⊆ vec_plane",
			BySets(centeredData[3]))
		J, sitesDef := a.LetAs[Set[Fun[Nat, Real]]]("J", "T ∪ «originalSupport»")
		finiteCommonSites := a.Have(
			"the union of the finite original support and copied sites is finite",
			"finite(J)",
			By(sitesDef, centeredData[2], finiteT, finite_set.FiniteUnionImp.At(T, support)))
		copiesInCommonSites := a.Have(
			"the copied sites are common sites",
			"T ⊆ J",
			BySets(sitesDef))
		commonSitesInPlane := a.Have(
			"the copied sites and original support lie in the plane",
			"J ⊆ vec_plane",
			BySets(sitesDef, planeT, supportInPlane))
		oldInCommonSites := a.Have(
			"the old sites are common sites too",
			"S ⊆ J",
			BySets(copiedSites, copiesInCommonSites))
		commonSites := a.Have(
			"J is a finite set of the plane containing the old and copied sites",
			"finite(J) ∧ J ⊆ vec_plane ∧ S ⊆ J ∧ T ⊆ J",
			By(finiteCommonSites, commonSitesInPlane, copiesInCommonSites, oldInCommonSites))
		x, oldSite := a.ObtainAs[Fun[Nat, Real]](
			"choose an original signal site",
			"∃x:(num → real). x ∈ S",
			BySets(inhabitedS))
		xNew, newSite := a.ObtainAs[Fun[Nat, Real]](
			"choose a newly copied site",
			"∃xNew:(num → real). xNew ∈ T ∧ xNew ∉ S",
			BySets(copiedSites, moreSites))
		twoSites := a.Have(
			"the chosen pair witnesses that J has two distinct sites",
			"∃x y:(num → real). x ∈ J ∧ y ∈ J ∧ x ≠ y",
			Witness(x),
			Witness(xNew),
			BySets(oldSite, newSite, oldInCommonSites, copiesInCommonSites))
		originalPadding := a.Have(
			"the original rows are padded off J",
			"∀s:(num → real). ∀e:num. s ∉ J ∧ e ∈ E ⇒ V(s, e) = λi:num. 0",
			BySets(Normalized, sitesDef))
		copyPadding := a.Have(
			"copying changes only labels on T, so the copied rows are padded off J",
			"∀s:(num → real). ∀e:num. s ∉ J ∧ e ∈ E ⇒ signal_copy(E, V, z, T, s, e) = λi:num. 0",
			BySets(Normalized, originalPadding, commonSites, At(SignalCopyDef.Inst[B](), E, V, z, T)))
		source := a.Have(
			"the original label tensor is nonzero and lives on J",
			"site_tensor_on(R, J, label_tensor(R, E, V)) ∧ site_nonzero(R, label_tensor(R, E, V))",
			By(
				commutative,
				commonSites,
				centeredData[0],
				centeredData[1],
				oneNonzero,
				originalPadding,
				LabelTensorOn.At(ops, J, E, V),
				LabelTensorNonzero.At(ops, E, V)))
		target := a.Have(
			"the copied label tensor is nonzero and lives on the same J",
			"site_tensor_on(R, J, «copiedTensor») ∧ site_nonzero(R, «copiedTensor»)",
			By(
				commutative,
				commonSites,
				centeredData[0],
				centeredData[1],
				oneNonzero,
				copyPadding,
				LabelTensorOn.At(ops, J, E, copied),
				LabelTensorNonzero.At(ops, E, copied)))
		a.Show(
			"the copied sites with the original support are such a set",
			Witness(J),
			By(commonSites, twoSites, source, target))
	})
}

// poweredFormats places the two padded powers on J: the power of Y with the returned diagonal on S,
// and the power of X with the borrowed diagonal on T. The first is nonzero, since over a domain a
// nonzero power times a nonzero diagonal is nonzero.
func poweredFormats(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀J S T:set(num → real). " +
			"∀X Y:site_tensor(A, num → real). " +
			"∀n q N:num.",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
			"T ⊆ J",
			"site_tensor_on(R, J, X)",
			"site_tensor_on(R, J, Y)",
			"site_nonzero(R, Y)",
			"0 < q",
		},
		Conclusion: "site_tensor_on(R, J, «returnedProduct») ∧ " +
			"site_tensor_on(R, J, «borrowedProduct») ∧ " +
			"site_nonzero(R, «returnedProduct»)",
		Abbrev: Abbrev{
			{Name: "returnedProduct", Text: "site_product(R, " +
				"    site_power(R, Y, n), " +
				"    site_diagonal(R, S, number_labels(q)))"},
			{Name: "borrowedProduct", Text: "site_product(R, " +
				"    site_power(R, X, n), " +
				"    site_diagonal(R, T, number_labels(N)))"},
		},
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		J, S, T *Expr[Set[Fun[Nat, Real]]],
		X, Y *Expr[SiteTensor[A, Fun[Nat, Real]]],
		n, q, N *Expr[Nat],
		finiteSites, oldSites, copiedSites, sourceFormat, targetFormat, nonzeroTarget, positiveSize Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		commutative := integral_domain.Ring.Read(R)
		oneNonzero := integral_domain.OneNotZero.Read(R)
		returnedLabels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(q)")
		borrowedLabels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(N)")
		poweredX := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_power(R, X, n)")
		poweredY := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_power(R, Y, n)")
		returned := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_diagonal(R, S, number_labels(q))")
		borrowed := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_diagonal(R, T, number_labels(N))")
		powerFormats := a.Have(
			"both powers live on J",
			"site_tensor_on(R, J, site_power(R, X, n)) ∧ site_tensor_on(R, J, site_power(R, Y, n))",
			By(
				Normalized,
				commutative,
				sourceFormat,
				targetFormat,
				tensor_spectrum_geometry.SitePowerDef.At(ops, X, n),
				tensor_spectrum_geometry.SitePowerDef.At(ops, Y, n),
				site_tensor.PowerOn.At(ops, J, X, n),
				site_tensor.PowerOn.At(ops, J, Y, n)))
		diagonalFormats := a.Have(
			"both numbered diagonals live on J",
			"site_tensor_on(R, J, site_diagonal(R, S, number_labels(q))) ∧ "+
				"site_tensor_on(R, J, site_diagonal(R, T, number_labels(N)))",
			By(
				commutative,
				finiteSites,
				oldSites,
				copiedSites,
				site_tensor.NumberLabelsCard.At(q),
				site_tensor.NumberLabelsCard.At(N),
				site_tensor.DiagonalOn.At(ops, J, S, returnedLabels),
				site_tensor.DiagonalOn.At(ops, J, T, borrowedLabels)))
		formats := a.Have(
			"the two products are tensors on J",
			"site_tensor_on(R, J, «returnedProduct») ∧ site_tensor_on(R, J, «borrowedProduct»)",
			By(
				commutative,
				powerFormats,
				diagonalFormats,
				site_tensor.ProductOn.At(ops, J, poweredY, returned),
				site_tensor.ProductOn.At(ops, J, poweredX, borrowed)))
		y, nonzeroY := a.ObtainAs[Fun2[Fun[Nat, Real], Nat, Nat]](
			"choose a nonzero coefficient of Y",
			"∃y:((num → real) → num → num). Y.coeff(y) ≠ R.zero",
			By(nonzeroTarget, site_tensor.SiteNonzeroDef.At(ops, Y)))
		powerNonzero := a.Have(
			"the power of Y is nonzero",
			"site_nonzero(R, site_power(R, Y, n))",
			By(
				Normalized,
				R,
				targetFormat,
				nonzeroY,
				tensor_spectrum_geometry.SitePowerDef.At(ops, Y, n),
				site_tensor.PowerNonzero.At(ops, J, Y, n, y)))
		returnedNonzero := a.Have(
			"the returned diagonal is nonzero since its alphabet is nonempty",
			"site_nonzero(R, site_diagonal(R, S, number_labels(q)))",
			ByArith(
				oneNonzero,
				positiveSize,
				site_tensor.NumberLabelsCard.At(q),
				cardinality.CardEqZero.At(returnedLabels),
				site_tensor.DiagonalNonzero.At(ops, S, returnedLabels)))
		w, nonzeroPowerWord := a.ObtainAs[Fun2[Fun[Nat, Real], Nat, Nat]](
			"choose a nonzero coefficient of the power",
			"∃w:((num → real) → num → num). site_power(R, Y, n).coeff(w) ≠ R.zero",
			By(powerNonzero, site_tensor.SiteNonzeroDef.At(ops, poweredY)))
		l, nonzeroDiagWord := a.ObtainAs[Fun2[Fun[Nat, Real], Nat, Nat]](
			"choose a nonzero coefficient of the returned diagonal",
			"∃l:((num → real) → num → num). site_diagonal(R, S, number_labels(q)).coeff(l) ≠ R.zero",
			By(returnedNonzero, site_tensor.SiteNonzeroDef.At(ops, returned)))
		pairedWord := a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:(num → real). label_pair(w(s), l(s))")
		powerFormat := a.Conjuncts(
			powerFormats,
			"the power of X is on J",
			"the power of Y is on J")[1]
		returnedFormat := a.Conjuncts(
			diagonalFormats,
			"the returned diagonal is on J",
			"the borrowed diagonal is on J")[0]
		productCoefficient := a.Have(
			"the product has a nonzero coefficient at the paired word",
			"«returnedProduct».coeff(λs:(num → real). label_pair(w(s), l(s))) ≠ R.zero",
			By(
				R,
				powerFormat,
				returnedFormat,
				nonzeroPowerWord,
				nonzeroDiagWord,
				site_tensor.ProductNonzero.At(ops, J, poweredY, returned, w, l)))
		nonzeroProduct := a.Have(
			"the paired word witnesses that the first product is nonzero",
			"site_nonzero(R, «returnedProduct»)",
			Simp(Fwd(site_tensor.SiteNonzeroDef)),
			Witness(pairedWord),
			By(productCoefficient))
		a.Show(
			"both products are tensors on J and the first is nonzero",
			By(formats, nonzeroProduct))
	})
}

// revealPowerPrices reads the prices off the spectral comparison. Every spectral point on J orders
// the padded copied power below the padded original power, so their prices are ordered, and each
// price is n times the price of its label tensor plus the price of its numbered diagonal.
func revealPowerPrices(ctx *Script) *GoalStackNode {
	readPrice := spectralComparisonPrices(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀S T J:set(num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"spectral_prices(R, vec_plane, H)",
			"1 < card(image(z, E))",
			"finite(J) ∧ " +
				"J ⊆ vec_plane ∧ " +
				"S ⊆ J ∧ " +
				"T ⊆ J ∧ " +
				"(∃x y:(num → real). x ∈ J ∧ y ∈ J ∧ x ≠ y) ∧ " +
				"site_tensor_on(R, J, label_tensor(R, E, V)) ∧ " +
				"site_nonzero(R, label_tensor(R, E, V)) ∧ " +
				"site_tensor_on(R, J, «copiedTensor») ∧ " +
				"site_nonzero(R, «copiedTensor»)",
			"site_tensor_on(R, J, «paddedCopiedPower») ∧ " +
				"site_tensor_on(R, J, «paddedOriginalPower») ∧ " +
				"site_nonzero(R, «paddedCopiedPower»)",
			"∀f:(site_tensor(A, num → real) → real). " +
				"    asymptotic_spectrum(R, J, f) ⇒ f(«paddedCopiedPower») ≤ f(«paddedOriginalPower»)",
		},
		Conclusion: "&n * signal_price(R, H, E, signal_copy(E, V, z, T)) + " +
			"&n * price_diversity(R, H, S) * log(&card(image(z, E))) / log(&2) ≤ " +
			"&n * signal_price(R, H, E, V) + " +
			"price_diversity(R, H, T) * log(&(«poweredAlphabetSize» * «borrowedOverhead»)) / log(&2)",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		H *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		E *Expr[Set[Nat]],
		V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		z *Arrow[Nat, B],
		S, T, J *Expr[Set[Fun[Nat, Real]]],
		n *Expr[Nat],
		prices, nontrivialSignal, commonSites, formats, comparison Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		commutative := integral_domain.Ring.Read(R)
		plane := a.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
		copied := a.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Nat]]("signal_copy(E, V, z, T)")
		X := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("label_tensor(R, E, V)")
		Y := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«copiedTensor»")
		U := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«paddedCopiedPower»")
		Z := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«paddedOriginalPower»")
		d := a.TermAs[Nat]("card(image(z, E))")
		q := a.TermAs[Nat]("«poweredAlphabetSize»")
		borrowedSize := a.TermAs[Nat]("«poweredAlphabetSize» * «borrowedOverhead»")
		priceLaws := a.Conjuncts(
			a.Unfolded(prices, spectral_prices.SpectralPricesDef),
			"the pairwise prices define a metric",
			"every finite set of at least two sites admits a price-reading spectrum")
		f, spectrumReading := a.UnpackAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]](
			GroupPremises(commonSites, priceLaws[1].At(J)), "f")
		priceOrder := a.Have(
			"spectral comparison bounds the two tensor prices",
			"H(«paddedCopiedPower») ≤ H(«paddedOriginalPower»)",
			By(
				commutative,
				prices,
				commonSites,
				formats,
				spectrumReading,
				comparison.At(f),
				At(readPrice, ops, plane, J, H, f, U, Z)))
		signalSize := a.Have(
			"the nonconstant signal has positive alphabet size",
			"0 < card(image(z, E)) ∧ "+
				"0 < «poweredAlphabetSize» ∧ "+
				"0 < «poweredAlphabetSize» * «borrowedOverhead»",
			ByArith(nontrivialSignal))
		planeSites := a.Have(
			"the two distinct sites of J are sites of the plane",
			"∃x y:(num → real). x ∈ vec_plane ∧ y ∈ vec_plane ∧ x ≠ y",
			BySets(commonSites))
		returnedPrice := a.Have(
			"the target price adds the price of the returned diagonal",
			"H(«paddedCopiedPower») = "+
				"&n * signal_price(R, H, E, signal_copy(E, V, z, T)) + "+
				"price_diversity(R, H, S) * log(&«poweredAlphabetSize») / log(&2)",
			By(
				R,
				prices,
				planeSites,
				commonSites,
				signalSize,
				SignalPriceDef.At(ops, H, E, copied),
				poweredDiagonalPrice.At(ops, plane, J, S, H, Y, n, q)))
		borrowedPrice := a.Have(
			"the source price adds the price of the borrowed diagonal",
			"H(«paddedOriginalPower») = "+
				"&n * signal_price(R, H, E, V) + "+
				"price_diversity(R, H, T) * log(&(«poweredAlphabetSize» * «borrowedOverhead»)) / log(&2)",
			By(
				R,
				prices,
				planeSites,
				commonSites,
				signalSize,
				SignalPriceDef.At(ops, H, E, V),
				poweredDiagonalPrice.At(ops, plane, J, T, H, X, n, borrowedSize)))
		powerLog := a.Have(
			"the logarithm of the powered alphabet is n times the alphabet logarithm",
			"log(&«poweredAlphabetSize») = &n * log(&card(image(z, E)))",
			ByArith(
				signalSize,
				real_pow.OfNumPow.At(d, n),
				real_exp_log.LogPow.At(a.TermAs[Real]("&card(image(z, E))"), n)))
		a.Show(
			"substitute the diagonal prices and the logarithm of the alphabet power",
			ByArith(priceOrder, returnedPrice, borrowedPrice, powerLog))
	})
}

// revealPoweredPrice compares the powered prices after adjoining the borrowed and returned diagonals.
func revealPoweredPrice(ctx *Script, poweredComparison *GoalStackNode) *GoalStackNode {
	commonSiteSet := revealCommonSites(ctx)
	padded := poweredFormats(ctx)
	powerPrices := revealPowerPrices(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀S T:set(num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, vec_plane, H)",
			"centered_labels(E, V)",
			"S ≠ ∅",
			"decodes_signal(E, V, z, S)",
			"S ⊆ T",
			"finite(T)",
			"T ⊆ vec_plane",
			"S ≠ T",
			"1 < card(image(z, E))",
			"1 ≤ n",
		},
		Conclusion: "&n * signal_price(R, H, E, «copiedLabels») + " +
			"&n * price_diversity(R, H, S) * log(&card(image(z, E))) / log(&2) ≤ " +
			"&n * signal_price(R, H, E, V) + " +
			"price_diversity(R, H, T) * log(&(«poweredAlphabetSize» * «borrowedOverhead»)) / log(&2)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		H *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		E *Expr[Set[Nat]],
		V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		z *Arrow[Nat, B],
		S, T *Expr[Set[Fun[Nat, Real]]],
		n *Expr[Nat],
		scalarField, prices, centered, inhabitedS, decodes, copiedSites, finiteT, planeT, moreSites, nontrivialSignal, positivePower Fact,
	) {
		F, fieldReading := a.UnpackAs[field.FieldOps[A]](scalarField, "F")
		domain := a.Have(
			"the coefficient ring is an integral domain",
			"integral_domain_on(R)",
			By(Normalized, fieldReading, field.FieldIntegralDomain.At(F)))
		J, commonSites := a.UnpackAs[Set[Fun[Nat, Real]]](
			GroupPremises(
				domain,
				centered,
				inhabitedS,
				copiedSites,
				finiteT,
				planeT,
				moreSites,
				At(commonSiteSet, R, E, V, z, S, T)),
			"J")
		X := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("label_tensor(R, E, V)")
		Y := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«copiedTensor»")
		q := a.TermAs[Nat]("«poweredAlphabetSize»")
		borrowedSize := a.TermAs[Nat]("«poweredAlphabetSize» * «borrowedOverhead»")
		poweredSize := a.Have(
			"tensor powering keeps the alphabet size positive",
			"0 < «poweredAlphabetSize»",
			ByArith(nontrivialSignal))
		formats := a.Have(
			"the two padded powers are tensors on J and the copied one is nonzero",
			"site_tensor_on(R, J, «paddedCopiedPower») ∧ "+
				"site_tensor_on(R, J, «paddedOriginalPower») ∧ "+
				"site_nonzero(R, «paddedCopiedPower»)",
			By(domain, commonSites, poweredSize, At(padded, R, J, S, T, X, Y, n, q, borrowedSize)))
		comparison := a.Have(
			"every spectral point on J orders the padded copied power below the padded original power",
			Statement{
				Binders: "∀f:(site_tensor(A, num → real) → real).",
				Hypotheses: []string{
					"asymptotic_spectrum(R, J, f)",
				},
				Conclusion: "f(«paddedCopiedPower») ≤ f(«paddedOriginalPower»)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("f")
				spectrum := b.Assume()
				b.Show(
					"the borrowed diagonal gives the required spectral comparison",
					By(
						scalarField,
						commonSites,
						formats,
						inhabitedS,
						copiedSites,
						centered,
						CenteredLabelsDef.At(E, V),
						decodes,
						positivePower,
						nontrivialSignal,
						spectrum,
						At(poweredComparison, R, J, S, T, E, V, z, f, n)))
			}))
		a.Show(
			"read the prices off the spectral comparison",
			By(
				domain,
				prices,
				nontrivialSignal,
				commonSites,
				formats,
				comparison,
				At(powerPrices, R, H, E, V, z, S, T, J, n)))
	})
}

// revealPriceBound handles equal site sets and a constant signal, then discards the fixed overhead of the powered bound.
func revealPriceBound(
	ctx *Script,
	headline string,
	poweredComparison *GoalStackNode,
) *GoalStackNode {
	powered := revealPoweredPrice(ctx, poweredComparison)
	removeOverhead := discardFixedPriceCost(ctx)
	return ctx.Theorem(headline, func(
		a *Argument,
		R *Expr[RingOps[A]],
		H *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		E *Expr[Set[Nat]],
		V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		z *Arrow[Nat, B],
		S, T *Expr[Set[Fun[Nat, Real]]],
		hypotheses Fact,
	) {
		a.Cases(a.TermAs[Bool]("S = T"))
		a.When(
			"revealing to the same set changes neither price nor diversity",
			func(b *Argument, sameSites Fact) {
				unchanged := b.Have(
					"copying a signal already decoded on those sites is free",
					"signal_price(R, H, E, signal_copy(E, V, z, T)) = signal_price(R, H, E, V)",
					sameSites.RwRev(),
					By(hypotheses, CenteredCopies.At(R, H, E, V, z, S)))
				b.Show(
					"both sides of the estimate are zero",
					ByArith(sameSites, unchanged))
			})
		a.Otherwise(
			"the larger set has a new site",
			func(b *Argument, moreSites Fact) {
				rowFacts := b.Have(
					"there are finitely many rows and at least one",
					"finite(E) ∧ E ≠ ∅",
					By(hypotheses, CenteredLabelsDef.At(E, V)))
				signals := b.TermAs[Set[B]]("image(z, E)")
				alphabet := b.Have(
					"the signal alphabet is finite and nonempty",
					"finite(image(z, E)) ∧ image(z, E) ≠ ∅",
					By(rowFacts, finite_set.FiniteImageNonempty.At(E, z)))
				b.Cases(b.TermAs[Bool]("card(image(z, E)) = 1"))
				b.When(
					"a one-valued signal is already decoded at every site",
					func(c *Argument, singleValue Fact) {
						atMostOne := c.Have(
							"the signal alphabet has at most one value",
							"card(image(z, E)) ≤ 1",
							ByArith(singleValue))
						_, single := c.ObtainAs[B](
							"all rows carry the same signal value",
							"∃b:B. image(z, E) ⊆ {b}",
							By(atMostOne, alphabet, cardinality.AtMostOneIffInSingleton.At(signals)))
						constant := c.Have(
							"the signal equals that value on every row",
							"∀e:num. e ∈ E ⇒ z(e) = b",
							BySets(single))
						decoded := c.Have(
							"every site thus decodes the signal",
							"decodes_signal(E, V, z, T)",
							Simp(Fwd(DecodesSignalDef)),
							Derive(func(e *Argument) {
								e.FixAs[Fun[Nat, Real]]("x")
								leftRow := e.FixAs[Nat]("e₁")
								rightRow := e.FixAs[Nat]("e₂")
								rows := e.Assume()
								e.Show(
									"both rows carry the sole signal value",
									By(Normalized, rows, constant.At(leftRow), constant.At(rightRow)))
							}))
						unchanged := c.Have(
							"the price of copying the already decoded constant signal is zero",
							"signal_price(R, H, E, signal_copy(E, V, z, T)) = signal_price(R, H, E, V)",
							By(hypotheses, decoded, CenteredCopies.At(R, H, E, V, z, T)))
						c.Show(
							"the bound is zero because log of one is zero",
							ByArith(singleValue, unchanged, real_exp_log.LogOne))
					})
				b.Otherwise(
					"use the comparison for all positive tensor powers",
					func(c *Argument, severalValues Fact) {
						d := c.TermAs[Nat]("card(image(z, E))")
						overhead := c.TermAs[Nat]("2 * card(T) + 1")
						copiedPrice := c.TermAs[Real]("signal_price(R, H, E, signal_copy(E, V, z, T))")
						originalPrice := c.TermAs[Real]("signal_price(R, H, E, V)")
						oldDiversity := c.TermAs[Real]("price_diversity(R, H, S)")
						newDiversity := c.TermAs[Real]("price_diversity(R, H, T)")
						positive := c.Have(
							"the finite nonempty signal alphabet and the fixed overhead have positive size",
							"0 < card(image(z, E)) ∧ 0 < 2 * card(T) + 1",
							ByArith(alphabet, cardinality.CardEqZero.At(signals)))
						nontrivialSignal := c.Have(
							"the finite nonconstant signal has at least two values",
							"1 < card(image(z, E))",
							ByArith(positive, severalValues))
						uniform := c.Have(
							"the price comparison holds at every positive power",
							Statement{
								Binders: "∀n:num.",
								Hypotheses: []string{
									"1 ≤ n",
								},
								Conclusion: "&n * signal_price(R, H, E, signal_copy(E, V, z, T)) + " +
									"&n * price_diversity(R, H, S) * log(&card(image(z, E))) / log(&2) ≤ " +
									"&n * signal_price(R, H, E, V) + " +
									"price_diversity(R, H, T) * log(&(card(image(z, E)) ^ n * (2 * card(T) + 1))) / log(&2)",
							},
							Derive(func(e *Argument) {
								n := e.FixAs[Nat]("n")
								positivePower := e.Assume()
								e.Show(
									"the powered bound at n",
									By(hypotheses, moreSites, nontrivialSignal, positivePower, At(powered, R, H, E, V, z, S, T, n)))
							}))
						c.Show(
							"discard the fixed overhead using the bound for all positive powers",
							By(
								positive,
								uniform,
								At(removeOverhead, copiedPrice, originalPrice, oldDiversity, newDiversity, d, overhead)))
					})
			})
	})
}
