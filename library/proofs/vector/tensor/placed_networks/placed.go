// placed.go — a wire, placed and adjoined: what a wire between two sites costs,
// and what adjoining one to a tensor gives — a nonzero tensor, a restriction of
// the product with the wire both ways, a tensor on the indices and the wire's
// ends — and adds to its price.

package placed_networks

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_coordinates"
	"github.com/euc-ai/xugo/library/registry"
)

// PlacedWirePrice — a wire carrying the labels L between two indices α and β,
// its ends placed at the sites p(α) and p(β) of M, costs the distance between
// the two sites times the binary logarithm of its number of labels, whether or
// not its two ends share a site. Placed at p, the wire is, up to restriction
// both ways, the diagonal with the labels L on the sites of its ends. The
// prices live over a nonzero ring, so that diagonal has a nonzero coefficient;
// so does the wire on its two indices, and with it the placed wire. A
// restriction with a nonzero coefficient costs no more than what it restricts,
// so the placed wire and the diagonal, each a restriction of the other, cost
// the same: the diversity of the two sites times log₂ of the number of labels,
// and the diversity of two sites is their distance.
var PlacedWirePrice = placedWirePriceThm{family.Add(registry.ProofEntry{
	Name: "PlacedWirePrice",
	Key:  "prop_d0abd0d8e7f32969",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀α β:num. " +
			"∀L:set(num → num). " +
			"∀p:(num → B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"p(α) ∈ M",
			"p(β) ∈ M",
			"finite(L)",
			"L ≠ ∅",
		},
		Conclusion: "H(«placedWire») = price_distance(R, H, p(α), p(β)) * log(&(card(L))) / log(&2)",
		Abbrev: Abbrev{
			// The wire with the labels L between the indices α and β, its indices
			// placed by p, and the diagonal with the labels L on the sites of its ends.
			{Name: "placedWire", Text: "site_group(R, site_diagonal(R, {α, β}, L), p)"},
			{Name: "endsDiagonal", Text: "site_diagonal(R, {p(α), p(β)}, L)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		α, β *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		p *Arrow[Nat, B],
		prices, twoSites, firstEnd, secondEnd, finiteL, nonempty Fact,
	) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		pair := a.TermAs[Set[Nat]]("{α, β}")
		ends := a.TermAs[Set[B]]("{p(α), p(β)}")
		wire := a.TermAs[site_tensor.SiteTensor[A, Nat]]("site_diagonal(R, {α, β}, L)")
		placed := a.TermAs[site_tensor.SiteTensor[A, B]]("«placedWire»")
		diagonal := a.TermAs[site_tensor.SiteTensor[A, B]]("«endsDiagonal»")

		nontrivial := a.Have(
			"spectral prices on a set with two distinct sites are prices over a nonzero ring",
			"R.one ≠ R.zero",
			By(prices, twoSites, Read(spectral_prices.PriceRingNonzero, R).At(M, H)))
		finitePair := a.Have(
			"the wire's two indices form a finite set",
			"finite({α, β})",
			By(finite_set.FiniteInsert.At(α, a.TermAs[Set[Nat]]("{β}")), finite_set.FiniteSing.At(β)))
		onEnds := a.Have(
			"the sites of its two ends form a finite set of sites of M",
			"finite({p(α), p(β)}) ∧ {p(α), p(β)} ⊆ M",
			BySets(
				firstEnd,
				secondEnd,
				finite_set.FiniteInsert.At(p.Apply(α), a.TermAs[Set[B]]("{p(β)}")),
				finite_set.FiniteSing.At(p.Apply(β))))
		restricted := a.Have(
			"placed at p, the wire is, up to restriction both ways, the "+
				"diagonal on the sites of its ends, the image of {α, β} under p",
			"site_restriction(R, {p(α), p(β)}, «placedWire», «endsDiagonal») ∧ "+
				"site_restriction(R, {p(α), p(β)}, «endsDiagonal», «placedWire»)",
			By(
				finitePair,
				finiteL,
				Read(index_placement.GroupDiagonal, R).At(pair, L, p),
				set_image.ImageClauses.At(p, α, a.TermAs[Set[Nat]]("{β}")),
				set_image.ImageClauses.At(p, β, a.TermAs[Set[Nat]]("∅"))))

		y, wireNonzero := a.UnpackAs[Fun2[Nat, Nat, Nat]](
			a.Unfolded(
				GroupPremises(nontrivial, nonempty, At(site_tensor.DiagonalNonzero, ring, pair, L)),
				site_tensor.SiteNonzeroDef),
			"y")
		wireOn := a.Have(
			"the wire on its two indices is a tensor on {α, β}",
			"site_tensor_on(R, {α, β}, site_diagonal(R, {α, β}, L))",
			By(
				finitePair,
				finiteL,
				Read(site_tensor.DiagonalOn, R).At(pair, pair, L),
				set_order.SubsetRefl.At(pair)))
		placedNonzero := a.Have(
			"with a nonzero coefficient, so the placed wire has one",
			"site_nonzero(R, «placedWire»)",
			By(
				wireNonzero,
				site_tensor.OnOutside.Read(wireOn),
				site_tensor.OnOffChoiceZero.Read(wireOn),
				At(index_placement.GroupNonzero, ring, pair, wire, p, y)))
		samePrice := a.Have(
			"each a restriction of the other on the ends, and both with a "+
				"nonzero coefficient, the placed wire and the diagonal cost the same",
			"H(«placedWire») = H(«endsDiagonal»)",
			By(
				prices,
				onEnds,
				twoSites,
				restricted,
				placedNonzero,
				nontrivial,
				nonempty,
				At(site_tensor.DiagonalNonzero, ring, ends, L),
				Read(spectral_prices.PriceMutualRestriction, R).At(M, H, ends, placed, diagonal)))
		a.Show(
			"the diagonal costs the diversity of the two sites times log₂ "+
				"card(L), and the diversity of two sites is their distance",
			By(
				samePrice,
				prices,
				onEnds,
				twoSites,
				finiteL,
				nonempty,
				Read(spectral_prices.PriceDiagonal, R).At(M, H, ends, L),
				spectral_prices.PriceDistanceDef.At(ring, H, p.Apply(α), p.Apply(β))))
	}),
})}

// WiredNonzero — a nonzero tensor with a wire adjoined on two fresh indices,
// the wire carrying at least one label, is not zero. Where V is nonzero at a
// choice y, y is one of V's choices of labels on I and so carries the one
// label λk. 0 at α and β, outside I. Put one label l of L at both ends of y:
// the ends agree on a label of L, and with them cleared the choice is y again,
// so the wired coefficient there is V's at y.
var WiredNonzero = wiredNonzeroThm{family.Add(registry.ProofEntry{
	Name: "WiredNonzero",
	Key:  "prop_80e7e31833e5ef3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀V:site_tensor(A, num). ∀α β:num. ∀L:set(num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, I, V)",
			"α ∉ I",
			"β ∉ I",
			"L ≠ ∅",
			"site_nonzero(R, V)",
		},
		Conclusion: "site_nonzero(R, «wired»(V, α, β, L))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		α, β *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		onI, αOut, βOut, nonempty, nonzero Fact,
	) {
		_, atY := a.UnpackAs[Fun2[Nat, Nat, Nat]](a.Unfolded(nonzero, site_tensor.SiteNonzeroDef), "y")
		_, label := a.ObtainAs[Fun[Nat, Nat]](
			"L has a label l",
			"∃l:(num → num). l ∈ L",
			BySets(nonempty))
		choice := a.Have(
			"V is nonzero at y, so y is one of V's choices of labels on I",
			"y ∈ indexed_functions(I, λs:num. λk:num. 0, V.labels)",
			By(atY, site_tensor.OnOffChoiceZero.Read(onI)))
		ends := a.Have(
			"α and β lie outside I, so y carries the one label λk. 0 at both",
			"y(α) = (λk:num. 0) ∧ y(β) = (λk:num. 0)",
			BySets(
				choice,
				αOut,
				βOut,
				indexed_functions.IndexedFunctionsDef.At(
					I,
					a.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. λk:num. 0"),
					a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("V.labels"))))
		a.Do(Simp(Fwd(site_tensor.SiteNonzeroDef)))
		a.Take(a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i = α ∨ i = β, l, y(i))"))
		cleared := a.Have(
			"with the ends cleared, the choice that puts l at both ends of y is y again",
			"(λi:num. COND(i = α ∨ i = β, λk:num. 0, COND(i = α ∨ i = β, l, y(i)))) = y",
			Funext(),
			By(ends))
		a.Show(
			"its ends agree on the label l of L, so the wired coefficient there is V's at y, which is not zero",
			By(cleared, atY, label))
	}),
})}

// WiredProduct — adjoining a wire to a tensor is taking its tensor product
// with the wire: on the indices of V and the wire's two fresh ends, the tensor
// V with the wire carrying the labels L adjoined between α and β and the
// product of V with that wire are each a restriction of the other. Read with
// the wired labels, L at the ends and V's elsewhere, V is the tensor of its
// coefficients on I and the wire the tensor of its coefficients on the ends,
// and both coefficient families are arrays, finitely supported (CoeffArray). The wired
// coefficient at a choice of labels over the sites is V's at the choice's part
// on I times the wire's at its part on the ends, which is one where the ends
// agree on a label of L and zero elsewhere; at any other choice it is zero, the
// part on I then being no choice of V's. So the wired tensor is the
// juxtaposition of the two arrays, and the juxtaposition of two arrays and the
// product of their tensors restrict to each other (JoinProduct).
var WiredProduct = wiredProductThm{family.Add(registry.ProofEntry{
	Name: "WiredProduct",
	Key:  "prop_10d165eda0d046cf",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(num). ∀V:site_tensor(A, num). ∀α β:num. ∀L:set(num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, I, V)",
			"α ∉ I",
			"β ∉ I",
			"finite(L)",
		},
		Conclusion: "site_restriction(R, I ∪ {α, β}, «wired»(V, α, β, L), «product») ∧ " +
			"site_restriction(R, I ∪ {α, β}, «product», «wired»(V, α, β, L))",
		Abbrev: Abbrev{
			// The wire carrying the labels L between α and β, and V's product with it.
			{Name: "wire", Text: "site_diagonal(R, {α, β}, L)"},
			{Name: "product", Text: "site_product(R, V, «wire»)"},
			// The wired labels: L at the wire's ends, V's at every other index.
			{Name: "labels", Text: "«wired»(V, α, β, L).labels"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		α, β *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		onI, αOut, βOut, finiteL Fact,
	) {
		sites := a.TermAs[Set[Nat]]("I ∪ {α, β}")
		ends := a.TermAs[Set[Nat]]("{α, β}")
		labels := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«labels»")
		wire := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«wire»")
		finiteI, finiteLabels := site_tensor.OnFinite.Read(onI), site_tensor.OnLabelsFinite.Read(onI)
		offI, offChoices := site_tensor.OnOutside.Read(onI), site_tensor.OnOffChoiceZero.Read(onI)

		asV := a.Have(
			"on I the wired labels are V's, so V is the tensor of its coefficients on I with the wired labels",
			"V = site_tensor_of(λt:num. COND(t ∈ I, «labels»(t), {λk:num. 0}), V.coeff)",
			Simp(
				Fwd(site_tensor.SiteTensorData.Ext),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			By(αOut, βOut, offI))
		asWire := a.Have(
			"on the ends the wired labels are L, so the wire is the "+
				"tensor of its coefficients there with the wired labels",
			"«wire» = "+
				"site_tensor_of(λt:num. COND(t ∈ (I ∪ {α, β}) ∖ I, «labels»(t), {λk:num. 0}), «wire».coeff)",
			Simp(
				Fwd(site_tensor.SiteTensorData.Ext),
				Fwd(site_tensor.SiteDiagonalDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			BySets(αOut, βOut))
		offSites := a.Have(
			"off the sites the wired tensor carries the one label λk. 0, as V does off I",
			"∀t:num. t ∉ I ∪ {α, β} ⇒ «labels»(t) = {λk:num. 0}",
			BySets(offI))
		sitesLabels := a.Have(
			"so the wired labels are the ones a tensor on the sites carries",
			"(λt:num. COND(t ∈ I ∪ {α, β}, «labels»(t), {λk:num. 0})) = «labels»",
			Funext(),
			By(offSites))

		wireAt := a.Have(
			"the wire's coefficient at a choice's part on the ends is "+
				"one where the ends agree on a label of L, zero elsewhere",
			"∀y:(num → num → num). "+
				"    «wire».coeff(normalize_on((I ∪ {α, β}) ∖ I, λk:num. 0, y)) = "+
				"    COND(y(α) ∈ L ∧ y(α) = y(β), R.one, R.zero)",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				oneLabel := b.Have(
					"the part of y on the ends puts one label l of L at "+
						"both exactly when the ends of y agree on a label of L",
					"(∃l:(num → num). "+
						"    l ∈ L ∧ "+
						"    (λx:num. COND(x ∈ (I ∪ {α, β}) ∖ I, y(x), λk:num. 0)) = "+
						"    (λs:num. COND(s ∈ {α, β}, l, λk:num. 0))) ⇔ "+
						"y(α) ∈ L ∧ y(α) = y(β)",
					Derive(func(c *Argument) {
						c.Iff()
						c.Forward(
							"read at α and at β, such a part carries l at both ends",
							func(d *Argument, part Fact) {
								d.Show(
									"so y does",
									BySets(αOut, βOut, part))
							})
						c.Backward(
							"where the ends of y agree on a label of L, that label is the one",
							func(d *Argument, agree Fact) {
								d.Take(d.Term("y(α)"))
								d.Show(
									"the part of y on the ends carries y(α) at both",
									BySets(αOut, βOut, agree))
							})
					}))
				b.Show(
					"the wire's coefficient is one exactly at the choices that put one label of L at both ends",
					Simp(
						Fwd(site_tensor.SiteDiagonalDef),
						Fwd(site_tensor.SiteCoeffDef),
						Fwd(functions.NormalizeOnDef)),
					oneLabel.Rw(),
					Basic())
			}))
		coefficients := a.Have(
			"the wired coefficients juxtapose V's and the wire's: V's at "+
				"a choice's part on I times the wire's at its part on the ends",
			"(λy:(num → num → num). "+
				"    COND(y ∈ indexed_functions(I ∪ {α, β}, λs:num. λk:num. 0, «labels»), "+
				"        V.coeff(normalize_on(I, λk:num. 0, y)) * "+
				"        «wire».coeff(normalize_on((I ∪ {α, β}) ∖ I, λk:num. 0, y)), "+
				"        R.zero)) = "+
				"«wired»(V, α, β, L).coeff",
			Funext(),
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				cleared := b.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i = α ∨ i = β, λk:num. 0, y(i))")
				b.Cases(b.Term("y ∈ indexed_functions(I ∪ {α, β}, λs:num. λk:num. 0, «labels»)"))
				b.When(
					"at a choice of the wired labels over the sites",
					func(c *Argument, choice Fact) {
						parts := c.Conjuncts(
							c.Unfolded(choice, indexed_functions.IndexedFunctionsDef),
							"y carries a wired label at each site",
							"and the one label λk. 0 off the sites")
						partOnI := c.Have(
							"the part of y on I is y with the wire's ends cleared",
							"normalize_on(I, λk:num. 0, y) = (λi:num. COND(i = α ∨ i = β, λk:num. 0, y(i)))",
							Simp(Fwd(functions.NormalizeOnDef)),
							BySets(αOut, βOut, parts[1]))
						c.Show(
							"both are V's coefficient at y with its ends cleared where the ends "+
								"agree on a label of L, times one, and zero otherwise, times zero",
							By(
								partOnI,
								wireAt.At(y),
								choice,
								onI,
								site_tensor.OnCoeffIn.Read(R).At(I, V, cleared),
								comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(R)),
								comm_ring.MulRightZeroOn.Read(R)))
					})
				b.Otherwise(
					"at any other choice the juxtaposition is zero",
					func(c *Argument, notChoice Fact) {
						backOn := c.Have(
							"a choice whose ends agree on a label of L and which, "+
								"ends cleared, is one of V's is a choice over the sites",
							Statement{
								Hypotheses: []string{
									"y(α) ∈ L",
									"y(α) = y(β)",
									"(λi:num. COND(i = α ∨ i = β, λk:num. 0, y(i))) ∈ " +
										"indexed_functions(I, λs:num. λk:num. 0, V.labels)",
								},
								Conclusion: "y ∈ indexed_functions(I ∪ {α, β}, λs:num. λk:num. 0, «labels»)",
							},
							Derive(func(d *Argument) {
								given := d.Conjuncts(
									d.Assume(),
									"the end α carries a label of L",
									"the ends agree",
									"with the ends cleared y is one of V's choices")
								clearedChoice := d.Unfolded(given[2], indexed_functions.IndexedFunctionsDef)
								d.Show(
									"at an index of I y carries V's label, at the ends a label of L, and elsewhere the one label λk. 0",
									Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
									BySets(αOut, βOut, given[0], given[1], clearedChoice))
							}))
						c.Show(
							"so where the ends of y agree on a label of L, y with its ends cleared "+
								"is no choice of V's, and the wired coefficient, V's there, is zero",
							By(notChoice, backOn, offChoices.At(cleared)))
					})
			}))

		onSites := a.Have(
			"the sites are finitely many and contain I, and the wired labels are finitely many at each",
			"finite(I ∪ {α, β}) ∧ I ⊆ I ∪ {α, β} ∧ (∀s:num. finite(«labels»(s)))",
			BySets(
				finiteL,
				finiteI,
				finiteLabels,
				finite_set.FiniteUnion.At(I, ends),
				finite_set.FiniteInsert.At(α, a.TermAs[Set[Nat]]("{β}")),
				finite_set.FiniteSing.At(β)))
		vArray := a.Have(
			"V's coefficients are an array on I over the wired labels, which are V's there",
			"V.coeff ∈ (free_module_record(R, indexed_functions(I, λs:num. λk:num. 0, «labels»))).carrier",
			By(onI, αOut, βOut, tensor_coordinates.CoeffArray.Read(R).At(I, V, labels)))
		rest := a.Have(
			"the sites besides I are the wire's two ends",
			"(I ∪ {α, β}) ∖ I = {α, β}",
			BySets(αOut, βOut))
		wireOn := a.Have(
			"the wire is a tensor on its two ends",
			"site_tensor_on(R, {α, β}, «wire»)",
			By(
				finiteL,
				Read(site_tensor.DiagonalOn, R).At(ends, ends, L),
				set_order.SubsetRefl.At(ends),
				finite_set.FiniteInsert.At(α, a.TermAs[Set[Nat]]("{β}")),
				finite_set.FiniteSing.At(β)))
		endLabels := a.Have(
			"at its ends the wired labels are the wire's",
			"∀s:num. s ∈ {α, β} ⇒ «labels»(s) = «wire».labels(s)",
			Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteLabelsDef)),
			BySets())
		wireArray := a.Have(
			"the wire's coefficients are an array on the ends over the wired labels",
			"«wire».coeff ∈ "+
				"(free_module_record(R, indexed_functions((I ∪ {α, β}) ∖ I, λs:num. λk:num. 0, «labels»))).carrier",
			rest.Rw(),
			By(wireOn, endLabels, tensor_coordinates.CoeffArray.Read(R).At(ends, wire, labels)))
		a.Show(
			"the wired tensor juxtaposes the two arrays, whose tensors "+
				"are V and the wire: it and the product restrict to each other",
			By(
				asV,
				asWire,
				coefficients,
				sitesLabels,
				vArray,
				wireArray,
				onSites,
				Read(tensor_coordinates.JoinProduct, R).At(
					sites,
					I,
					labels,
					a.TermAs[Fun[Fun2[Nat, Nat, Nat], A]]("V.coeff"),
					a.TermAs[Fun[Fun2[Nat, Nat, Nat], A]]("«wire».coeff"))))
	}),
})}

// WiredOn — adjoining to a tensor on I a wire on two fresh indices, the wire
// carrying finitely many labels, gives a tensor on I and the wire's two ends:
// the wired tensor is a restriction, on those indices, of the product of the
// tensor with the wire (WiredProduct), and a restriction on a set of sites is a
// tensor on it.
var WiredOn = wiredOnThm{family.Add(registry.ProofEntry{
	Name: "WiredOn",
	Key:  "prop_238ab4d47e0dcb15",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(num). ∀V:site_tensor(A, num). ∀α β:num. ∀L:set(num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, I, V)",
			"α ∉ I",
			"β ∉ I",
			"finite(L)",
		},
		Conclusion: "site_tensor_on(R, I ∪ {α, β}, «wired»(V, α, β, L))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		α, β *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		onI, αOut, βOut, finiteL Fact,
	) {
		a.Show(
			"the wired tensor restricts to V's product with the wire on "+
				"I and the ends, and a restriction there is a tensor there",
			By(
				onI,
				αOut,
				βOut,
				finiteL,
				Read(WiredProduct, R).At(I, V, α, β, L),
				site_tensor.RestrictionOn.Read(R).At(
					a.TermAs[Set[Nat]]("I ∪ {α, β}"),
					a.TermAs[site_tensor.SiteTensor[A, Nat]]("«wired»(V, α, β, L)"),
					a.TermAs[site_tensor.SiteTensor[A, Nat]]("site_product(R, V, site_diagonal(R, {α, β}, L))"))))
	}),
})}

// WiredPrice — adjoining to a nonzero tensor V a wire between two fresh
// indices α and β, carrying a nonempty finite set L of labels, and placing the
// indices at sites of M, adds to the price of the placed V the distance between
// the sites of the wire's ends times the binary logarithm of the number of
// labels. The wired tensor and the product of V with the wire restrict to each
// other on the indices of V and the wire's ends (WiredProduct); placed, they
// still do on the sites the indices land at, and both have a nonzero
// coefficient there, so they cost the same. The placed product costs the placed
// V plus the placed wire (PlacedProductPrice), and the placed wire costs the
// distance between its ends times log₂ of the number of labels
// (PlacedWirePrice).
var WiredPrice = wiredPriceThm{family.Add(registry.ProofEntry{
	Name: "WiredPrice",
	Key:  "prop_ab588a9dcdd4b860",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀α β:num. " +
			"∀L:set(num → num). " +
			"∀p:(num → B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, V)",
			"site_nonzero(R, V)",
			"α ∉ I",
			"β ∉ I",
			"finite(L)",
			"L ≠ ∅",
			"image(p, I) ⊆ M",
			"p(α) ∈ M",
			"p(β) ∈ M",
		},
		Conclusion: "H(site_group(R, «wired»(V, α, β, L), p)) = " +
			"H(site_group(R, V, p)) + price_distance(R, H, p(α), p(β)) * log(&(card(L))) / log(&2)",
		Abbrev: Abbrev{
			// The wire carrying the labels L between α and β, and V's product with it.
			{Name: "wire", Text: "site_diagonal(R, {α, β}, L)"},
			{Name: "product", Text: "site_product(R, V, «wire»)"},
		},
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		α, β *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		p *Arrow[Nat, B],
		prices, twoSites, onI, nonzero, αOut, βOut, finiteL, nonempty, inside, firstEnd, secondEnd Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		ringOps := a.TermAs[module_record.RingOps[A]]("R")
		sites := a.TermAs[Set[Nat]]("I ∪ {α, β}")
		ends := a.TermAs[Set[Nat]]("{α, β}")
		wired := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«wired»(V, α, β, L)")
		wire := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«wire»")
		product := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«product»")
		placedSites := a.TermAs[Set[B]]("image(p, I ∪ {α, β})")
		placedWired := a.TermAs[site_tensor.SiteTensor[A, B]]("site_group(R, «wired»(V, α, β, L), p)")
		placedProduct := a.TermAs[site_tensor.SiteTensor[A, B]]("site_group(R, «product», p)")

		onSites := a.Have(
			"the indices of V and the wire's ends are finitely many and contain I and the ends",
			"finite(I ∪ {α, β}) ∧ I ⊆ I ∪ {α, β} ∧ {α, β} ⊆ I ∪ {α, β}",
			BySets(
				site_tensor.OnFinite.Read(onI),
				finite_set.FiniteUnion.At(I, ends),
				finite_set.FiniteInsert.At(α, a.TermAs[Set[Nat]]("{β}")),
				finite_set.FiniteSing.At(β)))
		placed := a.Have(
			"placed by p they land at sites of M",
			"image(p, I ∪ {α, β}) ⊆ M",
			BySets(inside, firstEnd, secondEnd))
		factors := a.Have(
			"V and the wire are tensors on the indices of V and the wire's ends",
			"site_tensor_on(R, I ∪ {α, β}, V) ∧ site_tensor_on(R, I ∪ {α, β}, «wire»)",
			By(
				onI,
				onSites,
				finiteL,
				At(site_tensor.OnMono, ringOps, I, sites, V),
				Read(site_tensor.DiagonalOn, ring).At(sites, ends, L)))
		wireNonzero := a.Have(
			"spectral prices on two distinct sites live over a nonzero "+
				"ring, where the wire, with at least one label, is not zero",
			"site_nonzero(R, «wire»)",
			By(
				prices,
				twoSites,
				nonempty,
				Read(spectral_prices.PriceRingNonzero, ring).At(M, H),
				At(site_tensor.DiagonalNonzero, ringOps, ends, L)))
		productPrice := a.Have(
			"placed at p, the product of V with the wire costs the placed V plus the placed wire",
			"H(site_group(R, «product», p)) = H(site_group(R, V, p)) + H(site_group(R, «wire», p))",
			By(
				prices,
				twoSites,
				factors,
				nonzero,
				wireNonzero,
				placed,
				Read(PlacedProductPrice, R).At(M, H, sites, V, wire, p)))

		bothWays := a.Have(
			"the wired tensor and the product of V with the wire "+
				"restrict to each other on the indices of V and the ends",
			"site_restriction(R, I ∪ {α, β}, «wired»(V, α, β, L), «product») ∧ "+
				"site_restriction(R, I ∪ {α, β}, «product», «wired»(V, α, β, L))",
			By(onI, αOut, βOut, finiteL, Read(WiredProduct, ring).At(I, V, α, β, L)))
		w, atW := a.UnpackAs[Fun2[Nat, Nat, Nat]](
			a.Unfolded(
				GroupPremises(onI, αOut, βOut, nonempty, nonzero, At(WiredNonzero, ringOps, I, V, α, β, L)),
				site_tensor.SiteNonzeroDef),
			"w")
		wiredOn := a.Have(
			"the wired tensor is a tensor on the indices of V and the ends",
			"site_tensor_on(R, I ∪ {α, β}, «wired»(V, α, β, L))",
			By(onI, αOut, βOut, finiteL, Read(WiredOn, ring).At(I, V, α, β, L)))
		placedWiredNonzero := a.Have(
			"with a nonzero coefficient, so placed it has one",
			"site_nonzero(R, site_group(R, «wired»(V, α, β, L), p))",
			By(
				atW,
				site_tensor.OnOutside.Read(wiredOn),
				site_tensor.OnOffChoiceZero.Read(wiredOn),
				At(index_placement.GroupNonzero, ringOps, sites, wired, p, w)))
		y, atY := a.UnpackAs[Fun2[Nat, Nat, Nat]](a.Unfolded(nonzero, site_tensor.SiteNonzeroDef), "y")
		z, atZ := a.UnpackAs[Fun2[Nat, Nat, Nat]](a.Unfolded(wireNonzero, site_tensor.SiteNonzeroDef), "z")
		productOn := a.Have(
			"V ⊗ wire is a tensor on the indices of V and the ends",
			"site_tensor_on(R, I ∪ {α, β}, «product»)",
			By(factors, Read(site_tensor.ProductOn, ring).At(sites, V, wire)))
		placedProductNonzero := a.Have(
			"V ⊗ wire is nonzero at the pairing of y and z, a "+
				"domain having no zero divisors, and so is its placing",
			"site_nonzero(R, site_group(R, «product», p))",
			By(
				factors,
				atY,
				atZ,
				site_tensor.OnOutside.Read(productOn),
				site_tensor.OnOffChoiceZero.Read(productOn),
				Read(site_tensor.ProductNonzero, R).At(sites, V, wire, y, z),
				At(
					index_placement.GroupNonzero,
					ringOps,
					sites,
					product,
					p,
					a.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. label_pair(y(s), z(s))"))))
		samePrice := a.Have(
			"placed, the two still restrict to each other on the sites "+
				"the indices land at, and both are nonzero: they cost the same",
			"H(site_group(R, «wired»(V, α, β, L), p)) = H(site_group(R, «product», p))",
			By(
				prices,
				placed,
				twoSites,
				bothWays,
				placedWiredNonzero,
				placedProductNonzero,
				Read(index_placement.GroupRestriction, ring).At(sites, wired, product, p),
				Read(index_placement.GroupRestriction, ring).At(sites, product, wired, p),
				Read(spectral_prices.PriceMutualRestriction, ring).At(
					M, H, placedSites, placedWired, placedProduct)))
		a.Show(
			"and the placed wire costs the distance between the sites of its ends times log₂ card(L)",
			ByArith(
				samePrice,
				productPrice,
				prices,
				twoSites,
				firstEnd,
				secondEnd,
				finiteL,
				nonempty,
				Read(PlacedWirePrice, ring).At(M, H, α, β, L, p)))
	}),
})}
