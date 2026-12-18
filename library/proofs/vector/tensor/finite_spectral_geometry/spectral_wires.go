package finite_spectral_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// spectralGroupedDiagonal identifies the value of a placed diagonal with
// the value of the diagonal on its image.
var spectralGroupedDiagonal = spectralGroupedDiagonalThm{family.Add(registry.ProofEntry{
	Name: "spectralGroupedDiagonal",
	Key:  "prop_26fece75ba9d3f0b",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀J:set(B). " +
			"∀F:(site_tensor(A, B) → real). " +
			"∀q:(num → B). " +
			"∀L:set(num → num).",
		Hypotheses: []string{
			"finite(I)",
			"finite(L)",
			"finite(J)",
			"image(q, I) ⊆ J",
			"asymptotic_spectrum(R, J, F)",
		},
		Conclusion: "F(«placed diagonal») = F(«image diagonal»)",
		Abbrev: Abbrev{
			{Name: "placed diagonal", Text: "site_group(R, site_diagonal(R, I, L), q)"},
			{Name: "image diagonal", Text: "site_diagonal(R, image(q, I), L)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		J *Expr[Set[B]],
		F *Arrow[SiteTensor[A, B], Real],
		q *Arrow[Nat, B],
		L *Expr[Set[Fun[Nat, Nat]]],
		finiteI, finiteL, finiteJ, inside, spectrum Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		sites := a.TermAs[Set[B]]("image(q, I)")
		placed := a.TermAs[SiteTensor[A, B]]("«placed diagonal»")
		diagonal := a.TermAs[SiteTensor[A, B]]("«image diagonal»")
		restrictions := a.Have(
			"the placed diagonal and the diagonal on its image restrict to each other on J",
			"site_restriction(R, J, «placed diagonal», «image diagonal») ∧ "+
				"site_restriction(R, J, «image diagonal», «placed diagonal»)",
			By(
				R,
				finiteI,
				finiteL,
				finiteJ,
				inside,
				index_placement.GroupDiagonal.At(ring, I, L, q),
				site_tensor.RestrictionMono.At(ring, sites, J, placed, diagonal),
				site_tensor.RestrictionMono.At(ring, sites, J, diagonal, placed)))
		a.Show(
			"the restrictions in both directions give equality of spectral values",
			ByArith(
				spectrum,
				restrictions,
				asymptotic_spectrum.SpectralMonotone.At(ring, J, F, placed, diagonal),
				asymptotic_spectrum.SpectralMonotone.At(ring, J, F, diagonal, placed)))
	}),
})}

// SpectralIndexMove — moving index m of a placed tensor from its site p(m) to a site b of J
// multiplies the spectral value by at most the value of the wire from b to p(m) carrying the
// labels of m: two fresh indices placed at b and at p(m) form that wire, and the index moves
// along it.
var SpectralIndexMove = spectralIndexMoveThm{family.Add(registry.ProofEntry{
	Name: "SpectralIndexMove",
	Key:  "prop_82a2a33019c5e99f",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀J:set(B). " +
			"∀T:site_tensor(A, num). " +
			"∀F:(site_tensor(A, B) → real). " +
			"∀p:(num → B). " +
			"∀m:num. " +
			"∀b:B.",
		Hypotheses: []string{
			"site_tensor_on(R, I, T)",
			"m ∈ I",
			"image(p, I) ⊆ J",
			"b ∈ J",
			"finite(J)",
			"asymptotic_spectrum(R, J, F)",
		},
		Conclusion: "F(site_group(R, T, «move»)) ≤ " +
			"F(site_group(R, T, p)) * F(site_diagonal(R, {b, p(m)}, T.labels(m)))",
		Abbrev: Abbrev{{Name: "move", Text: "λi:num. COND(i = m, b, p(i))"}},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The tensor with the wire between α and β adjoined bounds the moved tensor; it restricts
		// from the product of T with the wire, whose placement costs at most the product of the
		// two placements.
		moveAlongWire := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀I:set(num). " +
				"∀J:set(B). " +
				"∀T:site_tensor(A, num). " +
				"∀F:(site_tensor(A, B) → real). " +
				"∀q:(num → B). " +
				"∀m α β:num.",
			Hypotheses: []string{
				"site_tensor_on(R, I, T)",
				"m ∈ I",
				"α ∉ I",
				"β ∉ I",
				"q(β) = q(m)",
				"«wired sites» ⊆ J",
				"finite(J)",
				"asymptotic_spectrum(R, J, F)",
			},
			Conclusion: "F(«moved tensor») ≤ F(site_group(R, T, q)) * F(«endpoint diagonal»)",
			Abbrev: Abbrev{
				{Name: "wired indices", Text: "I ∪ {α, β}"},
				{Name: "wired sites", Text: "image(q, «wired indices»)"},
				{Name: "endpoint sites", Text: "image(q, {α, β})"},
				{Name: "moved tensor", Text: "site_group(R, T, λi:num. COND(i = m, q(α), q(i)))"},
				{Name: "placed adjoined wire", Text: "site_group(R, «wired»(T, α, β, T.labels(m)), q)"},
				{Name: "wire", Text: "site_diagonal(R, {α, β}, T.labels(m))"},
				{Name: "placed diagonal", Text: "site_group(R, «wire», q)"},
				{Name: "endpoint diagonal", Text: "site_diagonal(R, {q(α), q(β)}, T.labels(m))"},
				{Name: "placed product", Text: "site_group(R, site_product(R, T, «wire»), q)"},
				{Name: "product of placements", Text: "site_product(R, site_group(R, T, q), «placed diagonal»)"},
			},
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			I *Expr[Set[Nat]],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, Nat]],
			F *Arrow[SiteTensor[A, B], Real],
			q *Arrow[Nat, B],
			m, α, β *Expr[Nat],
			onT, mIn, αOut, βOut, sameSite, inside, finiteJ, spectrum Fact,
		) {
			Rops := a.TermAs[RingOps[A]]("R")
			ends := a.TermAs[Set[Nat]]("{α, β}")
			indices := a.TermAs[Set[Nat]]("«wired indices»")
			sites := a.TermAs[Set[B]]("«wired sites»")
			endpointSites := a.TermAs[Set[B]]("«endpoint sites»")
			labels := a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(m)")
			wire := a.TermAs[SiteTensor[A, Nat]]("«wire»")
			wired := a.TermAs[SiteTensor[A, Nat]]("«wired»(T, α, β, T.labels(m))")
			product := a.TermAs[SiteTensor[A, Nat]]("site_product(R, T, «wire»)")
			moved := a.TermAs[SiteTensor[A, B]]("«moved tensor»")
			placedWired := a.TermAs[SiteTensor[A, B]]("«placed adjoined wire»")
			placedProduct := a.TermAs[SiteTensor[A, B]]("«placed product»")
			productOfPlacements := a.TermAs[SiteTensor[A, B]]("«product of placements»")
			placedT := a.TermAs[SiteTensor[A, B]]("site_group(R, T, q)")
			placedWire := a.TermAs[SiteTensor[A, B]]("«placed diagonal»")
			movedRestriction := a.Have(
				"the moved tensor is a restriction of the tensor with the wire adjoined",
				"site_restriction(R, «wired sites», «moved tensor», «placed adjoined wire»)",
				By(R, onT, mIn, αOut, βOut, sameSite, placed_networks.MoveAlongWire.At(Rops, I, T, q, m, α, β)))
			moveBound := a.Have(
				"moving the index costs at most the value of the tensor with the wire adjoined",
				"F(«moved tensor») ≤ F(«placed adjoined wire»)",
				By(
					inside,
					finiteJ,
					spectrum,
					movedRestriction,
					site_tensor.RestrictionMono.At(Rops, sites, J, moved, placedWired),
					asymptotic_spectrum.SpectralMonotone.At(Rops, J, F, moved, placedWired)))
			finite := a.Have(
				"the enlarged index set, the wire ends and the labels on the wire are finite",
				"finite(«wired indices») ∧ finite({α, β}) ∧ finite(T.labels(m))",
				By(
					onT,
					site_tensor.OnFinite.At(Rops, I, T),
					site_tensor.OnLabelsFinite.At(Rops, I, T, m),
					finite_set.FiniteInsert.At(α, a.TermAs[Set[Nat]]("{β}")),
					finite_set.FiniteSing.At(β),
					finite_set.FiniteUnion.At(I, ends)))
			wiredRestriction := a.Have(
				"adjoining the wire is a restriction of taking its tensor product with T",
				"site_restriction(R, «wired sites», «placed adjoined wire», «placed product»)",
				By(
					R,
					onT,
					αOut,
					βOut,
					finite,
					placed_networks.WiredProduct.At(Rops, I, T, α, β, labels),
					index_placement.GroupRestriction.At(Rops, indices, wired, product, q)))
			wiredBound := a.Have(
				"the tensor with the wire adjoined costs at most the product before placement",
				"F(«placed adjoined wire») ≤ F(«placed product»)",
				By(
					inside,
					finiteJ,
					spectrum,
					wiredRestriction,
					site_tensor.RestrictionMono.At(Rops, sites, J, placedWired, placedProduct),
					asymptotic_spectrum.SpectralMonotone.At(Rops, J, F, placedWired, placedProduct)))
			supports := a.Have(
				"the original indices and wire ends lie in the enlarged sets before and after placement",
				"I ⊆ «wired indices» ∧ "+
					"{α, β} ⊆ «wired indices» ∧ "+
					"image(q, I) ⊆ J ∧ "+
					"«endpoint sites» ⊆ J ∧ "+
					"«endpoint sites» = {q(α), q(β)}",
				BySets(inside))
			onIndices := a.Have(
				"T and the wire are tensors on the enlarged index set",
				"site_tensor_on(R, «wired indices», T) ∧ site_tensor_on(R, «wired indices», «wire»)",
				By(
					R,
					onT,
					finite,
					supports,
					site_tensor.OnMono.At(Rops, I, indices, T),
					site_tensor.DiagonalOn.At(Rops, indices, ends, labels)))
			placementBound := a.Have(
				"placement of the product costs at most the product of the placements",
				"F(«placed product») ≤ F(«product of placements»)",
				By(
					R,
					inside,
					finiteJ,
					spectrum,
					onIndices,
					index_placement.GroupProduct.At(Rops, indices, T, wire, q),
					site_tensor.RestrictionMono.At(Rops, sites, J, placedProduct, productOfPlacements),
					asymptotic_spectrum.SpectralMonotone.At(Rops, J, F, placedProduct, productOfPlacements)))
			multiplicative := a.Have(
				"the spectrum multiplies the values of the two placed tensors",
				"F(«product of placements») = F(site_group(R, T, q)) * F(«placed diagonal»)",
				By(
					R,
					onT,
					finiteJ,
					spectrum,
					finite,
					supports,
					onIndices,
					set_order.SubsetRefl.At(ends),
					site_tensor.DiagonalOn.At(Rops, ends, ends, labels),
					index_placement.GroupOn.At(Rops, I, T, q),
					index_placement.GroupOn.At(Rops, ends, wire, q),
					site_tensor.OnMono.At(Rops, a.TermAs[Set[B]]("image(q, I)"), J, placedT),
					site_tensor.OnMono.At(Rops, endpointSites, J, placedWire),
					asymptotic_spectrum.SpectralProduct.At(Rops, J, F, placedT, placedWire)))
			wireValue := a.Have(
				"the placed wire costs the same as the diagonal on its endpoints",
				"F(«placed diagonal») = F(«endpoint diagonal»)",
				By(R, finiteJ, spectrum, finite, supports, spectralGroupedDiagonal.At(Rops, ends, J, F, q, labels)))
			a.Show(
				"the move costs at most the value of T multiplied by the value of the endpoint diagonal",
				ByArith(moveBound, wiredBound, placementBound, multiplicative, wireValue))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			I *Expr[Set[Nat]],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, Nat]],
			F *Arrow[SiteTensor[A, B], Real],
			p *Arrow[Nat, B],
			m *Expr[Nat],
			b *Expr[B],
			onT, mIn, inside, bIn, finiteJ, spectrum Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			fresh := a.Have(
				"there are two distinct indices outside I for the ends of the wire",
				"∃α β:num. α ∉ I ∧ β ∉ I ∧ α ≠ β",
				By(onT, site_tensor.OnFinite.At(ring, I, T), num_segment.FiniteMissesTwo.At(I)))
			α, β, outside := a.Unpack2As[Nat, Nat](fresh, "α", "β")
			q, qDef := a.LetAs[Fun[Nat, B]]("q", "λi:num. COND(i = α, b, COND(i = β, p(m), p(i)))")
			positions := a.Have(
				"q leaves T in place and puts the two ends at the new and old sites",
				"q(α) = b ∧ q(β) = p(m) ∧ q(β) = q(m) ∧ (∀i:num. i ∈ I ⇒ q(i) = p(i)) ∧ image(q, I ∪ {α, β}) ⊆ J",
				BySets(mIn, inside, bIn, qDef, outside))
			movedByWire := a.TermAs[Fun[Nat, B]]("λi:num. COND(i = m, q(α), q(i))")
			moved := a.TermAs[Fun[Nat, B]]("«move»")
			same := a.Have(
				"the two descriptions of each placement agree at every index of T",
				"site_group(R, T, q) = site_group(R, T, p) ∧ "+
					"site_group(R, T, λi:num. COND(i = m, q(α), q(i))) = site_group(R, T, «move»)",
				By(
					onT,
					mIn,
					positions,
					At(site_tensor.OnOutside, ring, I, T),
					index_placement.GroupCongruence.At(ring, I, T, q, p),
					index_placement.GroupCongruence.At(ring, I, T, movedByWire, moved)))
			a.Show(
				"the wire supplies the spectral factor for the move",
				By(
					R,
					onT,
					mIn,
					finiteJ,
					spectrum,
					outside,
					positions,
					same,
					At(moveAlongWire, ring, I, J, T, F, q, m, α, β)))
		})
	}),
})}

// SpectralWireTriangle bounds the value of a binary wire by the product of
// the values of the two binary wires through an intermediate site.
var SpectralWireTriangle = spectralWireTriangleThm{family.Add(registry.ProofEntry{
	Name: "SpectralWireTriangle",
	Key:  "prop_baa6b06c09d41aab",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀F:(site_tensor(A, B) → real). ∀x y z:B.",
		Hypotheses: []string{
			"finite(J)",
			"asymptotic_spectrum(R, J, F)",
			"x ∈ J",
			"y ∈ J",
			"z ∈ J",
		},
		Conclusion: "F(site_diagonal(R, {x, z}, number_labels(2))) ≤ " +
			"F(site_diagonal(R, {y, z}, number_labels(2))) * F(site_diagonal(R, {x, y}, number_labels(2)))",
		Abbrev: Abbrev{
			{Name: "binary wire", Text: "site_diagonal(R, {0, 1}, number_labels(2))"},
			{Name: "triangle move", Text: "λp:(num → B). λi:num. COND(i = 0, x, p(i))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		F *Arrow[SiteTensor[A, B], Real],
		x, y, z *Expr[B],
		finiteJ, spectrum, xIn, yIn, zIn Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		ends := a.TermAs[Set[Nat]]("{0, 1}")
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
		wire := a.TermAs[SiteTensor[A, Nat]]("«binary wire»")
		p, pDef := a.LetAs[Fun[Nat, B]]("p", "λi:num. COND(i = 0, y, z)")
		moved := a.TermAs[Fun[Nat, B]]("«triangle move»(p)")
		zero := a.TermAs[Nat]("0")
		distinct := a.Have(
			"the two indices are distinct",
			"0 ≠ 1",
			ByArith())
		placement := a.Have(
			"the original wire joins y to z and moving its first end makes it join x to z",
			"0 ∈ {0, 1} ∧ p(0) = y ∧ image(p, {0, 1}) = {y, z} ∧ image(«triangle move»(p), {0, 1}) = {x, z}",
			BySets(pDef, distinct))
		finite := a.Have(
			"the wire ends and the binary alphabet are finite",
			"finite({0, 1}) ∧ finite(number_labels(2))",
			By(
				finite_set.FiniteInsert.At(zero, a.TermAs[Set[Nat]]("{1}")),
				finite_set.FiniteSing.At(a.TermAs[Nat]("1")),
				site_tensor.NumberLabelsCard.At(a.TermAs[Nat]("2"))))
		inside := a.Have(
			"the original and moved wire lie in J",
			"image(p, {0, 1}) ⊆ J ∧ image(«triangle move»(p), {0, 1}) ⊆ J",
			BySets(placement, xIn, yIn, zIn))
		alphabet := a.Have(
			"the first end carries the binary alphabet",
			"«binary wire».labels(0) = number_labels(2)",
			Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteLabelsDef)),
			By(placement))
		bound := a.Have(
			"the move is bounded by the original wire and the binary wire from x to y",
			"F(site_group(R, «binary wire», «triangle move»(p))) ≤ "+
				"F(site_group(R, «binary wire», p)) * F(site_diagonal(R, {x, y}, number_labels(2)))",
			By(
				R,
				xIn,
				finiteJ,
				spectrum,
				finite,
				placement,
				inside,
				alphabet,
				set_order.SubsetRefl.At(ends),
				site_tensor.DiagonalOn.At(ring, ends, ends, labels),
				SpectralIndexMove.At(ring, ends, J, wire, F, p, zero, x)))
		values := a.Have(
			"the two placed wires have the values of the diagonals on their endpoints",
			"F(site_group(R, «binary wire», «triangle move»(p))) = "+
				"F(site_diagonal(R, {x, z}, number_labels(2))) ∧ "+
				"F(site_group(R, «binary wire», p)) = F(site_diagonal(R, {y, z}, number_labels(2)))",
			By(
				R,
				finiteJ,
				spectrum,
				finite,
				placement,
				inside,
				spectralGroupedDiagonal.At(ring, ends, J, F, moved, labels),
				spectralGroupedDiagonal.At(ring, ends, J, F, p, labels)))
		a.Show(
			"read the bound on the three endpoint pairs",
			ByArith(bound, values))
	}),
})}

// ZeroWireIndexMove preserves the spectral value of a nonzero tensor when
// one index crosses a wire whose binary diagonal has value one.
var ZeroWireIndexMove = zeroWireIndexMoveThm{family.Add(registry.ProofEntry{
	Name: "ZeroWireIndexMove",
	Key:  "prop_a5636c12ca3eb53",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀J:set(B). " +
			"∀T:site_tensor(A, num). " +
			"∀F:(site_tensor(A, B) → real). " +
			"∀p:(num → B). " +
			"∀m:num. " +
			"∀b:B.",
		Hypotheses: []string{
			"∃D:field_on(A). R = field_ring(D)",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
			"m ∈ I",
			"image(p, I) ⊆ J",
			"b ∈ J",
			"finite(J)",
			"asymptotic_spectrum(R, J, F)",
			"F(site_diagonal(R, {b, p(m)}, number_labels(2))) = &1",
		},
		Conclusion: "F(site_group(R, T, «zero move»)) = F(site_group(R, T, p))",
		Abbrev: Abbrev{
			{Name: "zero move", Text: "λi:num. COND(i = m, b, p(i))"},
			{Name: "reverse move", Text: "λi:num. COND(i = m, p(m), «zero move»(i))"},
			{Name: "forward wire", Text: "site_diagonal(R, {b, p(m)}, T.labels(m))"},
			{Name: "reverse wire", Text: "site_diagonal(R, {p(m), b}, T.labels(m))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, Nat]],
		F *Arrow[SiteTensor[A, B], Real],
		p *Arrow[Nat, B],
		m *Expr[Nat],
		b *Expr[B],
		fieldRing, onT, nonzero, mIn, inside, bIn, finiteJ, spectrum, unitWire Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		ends := a.TermAs[Set[B]]("{b, p(m)}")
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(m)")
		wire := a.TermAs[SiteTensor[A, B]]("«forward wire»")
		moved := a.TermAs[Fun[Nat, B]]("«zero move»")
		movedBack := a.TermAs[Fun[Nat, B]]("«reverse move»")
		positions := a.Have(
			"the two ends and the moved placement remain in J",
			"{b, p(m)} ⊆ J ∧ {b, p(m)} ≠ ∅ ∧ image(«zero move», I) ⊆ J",
			BySets(mIn, inside, bIn))
		nonzeroLabels := a.Have(
			"the wire has a nonempty finite alphabet over the nontrivial ring",
			"finite({b, p(m)}) ∧ finite(T.labels(m)) ∧ T.labels(m) ≠ ∅ ∧ R.one ≠ R.zero",
			ByArith(
				R,
				onT,
				nonzero,
				finiteJ,
				spectrum,
				finite_set.FiniteInsert.At(b, a.TermAs[Set[B]]("{p(m)}")),
				finite_set.FiniteSing.At(a.TermAs[B]("p(m)")),
				site_tensor.OnLabelsFinite.At(ring, I, T, m),
				site_tensor.NonzeroLabelled.At(ring, I, T, m),
				cardinality.CardEqZero.At(labels),
				asymptotic_spectrum.SpectralOneNotZero.At(ring, J, F)))
		width := a.Have(
			"the binary logarithmic width of the two ends is zero",
			"&0 = log(F(site_diagonal(R, {b, p(m)}, number_labels(2)))) / log(&2)",
			ByArith(unitWire, real_exp_log.LogOne))
		wireValue := a.Have(
			"the wire is nonzero, so at zero width the direct sum law gives it value one",
			"F(«forward wire») = &1",
			By(
				R,
				fieldRing,
				finiteJ,
				spectrum,
				positions,
				nonzeroLabels,
				width,
				set_order.SubsetRefl.At(ends),
				site_tensor.DiagonalOn.At(ring, ends, ends, labels),
				site_tensor.DiagonalNonzero.At(ring, ends, labels),
				SoftDirectSum.At(ring, J, F, ends, wire, wire, a.TermAs[Real]("&0"))))
		back := a.Have(
			"the reverse move restores the index",
			"«zero move»(m) = b ∧ (∀i:num. i ∈ I ⇒ «reverse move»(i) = p(i))",
			BySets())
		restored := a.Have(
			"moving back restores the placed tensor",
			"site_group(R, T, «reverse move») = site_group(R, T, p)",
			By(
				onT,
				back,
				At(site_tensor.OnOutside, ring, I, T),
				index_placement.GroupCongruence.At(ring, I, T, movedBack, p)))
		oldSite := a.Have(
			"the old site lies in J",
			"p(m) ∈ J",
			BySets(positions))
		sameEnds := a.Have(
			"exchanging the two ends gives the same set of sites",
			"{p(m), b} = {b, p(m)}",
			BySets())
		backValue := a.Have(
			"the reverse wire also has value one",
			"F(«reverse wire») = &1",
			By(Normalized, sameEnds, wireValue))
		a.Show(
			"the moves in both directions have spectral factor one",
			ByArith(
				R,
				onT,
				mIn,
				inside,
				bIn,
				finiteJ,
				spectrum,
				positions,
				back,
				wireValue,
				restored,
				oldSite,
				backValue,
				SpectralIndexMove.At(ring, I, J, T, F, p, m, b),
				SpectralIndexMove.At(ring, I, J, T, F, moved, m, a.TermAs[B]("p(m)"))))
	}),
})}

// ZeroWirePlacementInvariant preserves the value of a nonzero tensor when each index
// moves between sites whose connecting binary wire has value one.
var ZeroWirePlacementInvariant = zeroWirePlacementInvariantThm{family.Add(registry.ProofEntry{
	Name: "ZeroWirePlacementInvariant",
	Key:  "prop_8720a04ab1902379",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀J:set(B). " +
			"∀T:site_tensor(A, num). " +
			"∀F:(site_tensor(A, B) → real). " +
			"∀p q:(num → B).",
		Hypotheses: []string{
			"∃D:field_on(A). R = field_ring(D)",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
			"image(p, I) ⊆ J",
			"image(q, I) ⊆ J",
			"finite(J)",
			"asymptotic_spectrum(R, J, F)",
			"∀i:num. i ∈ I ⇒ F(site_diagonal(R, {q(i), p(i)}, number_labels(2))) = &1",
		},
		Conclusion: "F(site_group(R, T, q)) = F(site_group(R, T, p))",
		Abbrev: Abbrev{
			{Name: "partly moved", Text: "λS:set(num). λi:num. COND(i ∈ S, q(i), p(i))"},
			{Name: "move one", Text: "λm:num. λS:set(num). λi:num. COND(i = m, q(m), «partly moved»(S, i))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, Nat]],
		F *Arrow[SiteTensor[A, B], Real],
		p, q *Arrow[Nat, B],
		fieldRing, onT, nonzero, pInside, qInside, finiteJ, spectrum, unitWires Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		finite := a.Have(
			"the tensor has finitely many indices",
			"finite(I)",
			By(onT, site_tensor.OnFinite.At(ring, I, T)))
		outside := a.Have(
			"the tensor has unit labels outside its indices",
			"∀i:num. i ∉ I ⇒ T.labels(i) = {λk:num. 0}",
			By(onT, At(site_tensor.OnOutside, ring, I, T)))
		invariant := a.Have(
			"moving the indices of a finite subset of I preserves the value",
			"∀S:set(num). finite(S) ∧ S ⊆ I ⇒ F(site_group(R, T, «partly moved»(S))) = F(site_group(R, T, p))",
			Derive(func(b *Argument) {
				b.FixAs[Set[Nat]]("S")
				given := b.Conjuncts(
					b.Assume(),
					"S is finite",
					"S lies in I")
				finiteS, contained := given[0], given[1]
				b.Show(
					"by induction on S, moving one index at a time",
					ByInduction(finite_set.FiniteInductFresh, finiteS, Generalizing(contained),
						Case(
							"moving no indices leaves the placement p",
							Simp(Fwd(set_basic.NotInEmpty)),
							Basic()),
						Case(
							"insert a fresh index and move it along its value-one wire",
							Derive(func(c *Argument) {
								m := c.FixAs[Nat]("m")
								c.FixAs[Set[Nat]]("K")
								step := c.Conjuncts(
									c.Assume(),
									"moving the indices of K preserves the value",
									"m has yet to move",
									"K is finite")
								carried, fresh := step[0], step[1]
								subset := c.Assume()
								positions := c.Have(
									"the fresh index still sits at p(m), and all placements stay in J",
									"m ∈ I ∧ K ⊆ I ∧ q(m) ∈ J ∧ image(«partly moved»(K), I) ⊆ J ∧ «partly moved»(K, m) = p(m)",
									BySets(subset, fresh, pInside, qInside))
								wire := c.Have(
									"the new index's wire has value one",
									"F(site_diagonal(R, {q(m), «partly moved»(K, m)}, number_labels(2))) = &1",
									By(positions, unitWires))
								samePlacement := c.Have(
									"inserting m describes the one-index move on I",
									"∀i:num. i ∈ I ⇒ «partly moved»(insert(m, K), i) = «move one»(m, K, i)",
									BySets())
								sameTensor := c.Have(
									"the two descriptions of the enlarged placement give the same tensor",
									"site_group(R, T, «partly moved»(insert(m, K))) = site_group(R, T, «move one»(m, K))",
									By(
										samePlacement,
										outside,
										index_placement.GroupCongruence.At(
											ring, I, T, c.TermAs[Fun[Nat, B]]("«partly moved»(insert(m, K))"),
											c.TermAs[Fun[Nat, B]]("«move one»(m, K)"))))
								c.Show(
									"the one-index identity extends the induction hypothesis",
									By(
										R,
										fieldRing,
										onT,
										nonzero,
										finiteJ,
										spectrum,
										wire,
										sameTensor,
										carried,
										positions,
										ZeroWireIndexMove.At(ring, I, J, T, F, c.TermAs[Fun[Nat, B]]("«partly moved»(K)"),
											m, c.TermAs[B]("q(m)"))))
							}))))
			}))
		a.Show(
			"moving every index gives the placement q",
			By(
				finite,
				outside,
				invariant.At(I),
				set_order.SubsetRefl.At(I),
				index_placement.GroupCongruence.At(
					ring, I, T, a.TermAs[Fun[Nat, B]]("«partly moved»(I)"), q)))
	}),
})}
