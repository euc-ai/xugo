// split.go — the prices of the exterior split: each term, placed with its new
// index at an end of the wire or between them, costs at most V plus its wires,
// and one split costs at most the larger of the two terms' bounds plus a bit.

package index_convexity

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/exterior_basis"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// --- A term of the split: one wire, or two through middle values -----------

// oneWirePrice — a term of the exterior split, its new index at a, costs at most V with m at a plus the wire a–b of L's labels.
// Place the term and V with the wire of labels L adjoined between α and β by q,
// which puts m at a and the other indices where p does; then m sits with the
// wire's end α, at a, and the term is a restriction of the wired V
// (ExteriorTermOneWire), so it costs no more. The term is nonzero at some y,
// where its guard puts a label of L at α, so L has a label; and V is nonzero,
// its term being nonzero (ExteriorTermNonzero). So the wired V costs V placed by q
// plus the distance from a to b times log₂ of the number of labels
// (WiredPrice).
var oneWirePrice = oneWirePriceThm{family.Add(registry.ProofEntry{
	Name: "oneWirePrice",
	Key:  "prop_f30eda69140fd3a7",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m α β Q:num. " +
			"∀L:set(num → num). " +
			"∀E:(num → num → num → num → A). " +
			"∀a b:B.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"α ≠ β",
			"V.labels(m) = number_labels(Q)",
			"finite(L)",
			"∀i r s j:num. E(i, r, s, j) ∈ R.carrier",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ M",
			"p(α) = a",
			"p(β) = b",
			"a ∈ M",
			"b ∈ M",
			"∃y:(num → num → num). («term»(V, m, α, β, Q, L, E)).coeff(y) ≠ R.zero",
		},
		Conclusion: "H(site_group(R, «term»(V, m, α, β, Q, L, E), λi:num. COND(i = m, a, p(i)))) ≤ " +
			"H(site_group(R, V, λi:num. COND(i = m, a, p(i)))) + " +
			"price_distance(R, H, a, b) * log(&(card(L))) / log(&2)",
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		m, α, β, Q *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		E *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, A]]],
		a, b *Expr[B],
		prices, twoSites, onI, mInI, αOut, βOut, αβ, mLabels, finiteL, entries, others, atA, atB, aIn, bIn, nonzero Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		ringOps := arg.TermAs[module_record.RingOps[A]]("R")
		sites := arg.TermAs[Set[Nat]]("I ∪ {α, β}")
		term := arg.TermAs[site_tensor.SiteTensor[A, Nat]]("«term»(V, m, α, β, Q, L, E)")
		q, qDef := arg.LetAs[Fun[Nat, B]]("q", "λi:num. COND(i = m, a, p(i))")
		finiteI := arg.Conjuncts(
			arg.Unfolded(onI, site_tensor.SiteTensorOnDef),
			"I is finite",
			"V has finitely many labels at each index",
			"an index outside I carries the one label λk. 0",
			"V's coefficients at its choices of labels lie in the ring",
			"and vanish at every other choice")[0]
		places := arg.Have(
			"q puts m and the wire's end α at a, the end β at b, and the other indices of I where p does",
			"q(α) = a ∧ q(β) = b ∧ q(α) = q(m) ∧ (∀i:num. i ∈ I ⇒ q(i) = COND(i = m, a, p(i)))",
			qDef.Rw(),
			By(atA, atB, mInI, αOut, βOut))
		inM := arg.Have(
			"so the indices and the wire's ends sit at sites of M",
			"q(α) ∈ M ∧ q(β) ∈ M ∧ image(q, I) ⊆ M ∧ image(q, I ∪ {α, β}) ⊆ M",
			BySets(places, others, aIn, bIn))
		finiteSites := arg.Have(
			"the indices and the wire's ends land at finitely many sites",
			"finite(image(q, I ∪ {α, β}))",
			By(
				finiteI,
				finite_set.FiniteImage.At(q, sites),
				finite_set.FiniteUnion.At(I, arg.TermAs[Set[Nat]]("{α, β}")),
				finite_set.FiniteInsert.At(α, arg.TermAs[Set[Nat]]("{β}")),
				finite_set.FiniteSing.At(β)))
		restricted := arg.Have(
			"m sits with the wire's end α, so placed by q the term is a restriction of V with the wire",
			"site_restriction(R, "+
				"    image(q, I ∪ {α, β}), "+
				"    site_group(R, «term»(V, m, α, β, Q, L, E), q), "+
				"    site_group(R, «wired»(V, α, β, L), q))",
			By(
				onI,
				mInI,
				αOut,
				βOut,
				αβ,
				mLabels,
				finiteL,
				entries,
				places,
				Read(placed_networks.ExteriorTermOneWire, ring).At(I, V, q, m, α, β, Q, L, E)))
		termOn := arg.Have(
			"the term is a tensor on I and the wire's ends",
			"site_tensor_on(R, I ∪ {α, β}, «term»(V, m, α, β, Q, L, E))",
			By(
				onI,
				mInI,
				αOut,
				βOut,
				finiteL,
				entries,
				Read(placed_networks.ExteriorTermOn, ring).At(I, V, m, α, β, Q, L, E)))
		y, atY := arg.UnpackAs[Op[Nat]](nonzero, "y")
		placedNonzero := arg.Have(
			"nonzero at y, the term is nonzero placed by q",
			"∃z:(B → num → num). site_group(R, «term»(V, m, α, β, Q, L, E), q).coeff(z) ≠ R.zero",
			By(
				site_tensor.OnOutside.Read(termOn),
				site_tensor.OnOffChoiceZero.Read(termOn),
				atY,
				At(index_placement.GroupNonzero, ringOps, sites, term, q, y)))
		below := arg.Have(
			"a restriction with a nonzero coefficient costs no more than what it restricts",
			"H(site_group(R, «term»(V, m, α, β, Q, L, E), q)) ≤ H(site_group(R, «wired»(V, α, β, L), q))",
			By(
				prices,
				finiteSites,
				inM,
				twoSites,
				restricted,
				placedNonzero,
				Read(spectral_prices.PriceRestriction, ring).At(
					M,
					H,
					arg.TermAs[Set[B]]("image(q, I ∪ {α, β})"),
					arg.TermAs[site_tensor.SiteTensor[A, B]]("site_group(R, «term»(V, m, α, β, Q, L, E), q)"),
					arg.TermAs[site_tensor.SiteTensor[A, B]]("site_group(R, «wired»(V, α, β, L), q)"))))
		nonempty := arg.Have(
			"at y the term's guard puts a label of L at α, so L has a label",
			"L ≠ ∅",
			BySets(atY))
		wirePrice := arg.Have(
			"V is nonzero, as its term is, so the wired V costs V placed "+
				"by q plus the wire's length times log₂ of its number of labels",
			"H(site_group(R, «wired»(V, α, β, L), q)) = "+
				"H(site_group(R, V, q)) + price_distance(R, H, q(α), q(β)) * log(&(card(L))) / log(&2)",
			By(
				prices,
				twoSites,
				onI,
				entries,
				atY,
				Read(placed_networks.ExteriorTermNonzero, ring).At(V, m, α, β, Q, L, E, y),
				αOut,
				βOut,
				finiteL,
				nonempty,
				inM,
				Read(placed_networks.WiredPrice, R).At(M, H, I, V, α, β, L, q)))
		arg.Show(
			"the term costs at most the wired V, which costs V plus the wire from a to b",
			By(below, wirePrice, places))
	}),
})}

// twoWirePrice — a term of the exterior split whose entry factors through a
// middle value, placed with its new index m at c, costs at most V with m at the
// site b of β plus a wire from a to c carrying the term's labels L and a wire
// from c to b carrying one label for each middle value. Adjoin the two wires to
// V through two fresh indices γ and δ, both placed at c: the term placed with m
// at c is a restriction of the two-wired tensor (ExteriorTermTwoWires), so being
// nonzero it costs no more; and each wire, adjoined to a nonzero tensor, adds
// the distance between the sites of its ends times log₂ of its number of labels
// (WiredPrice), the middle wire carrying as many labels as there are middle
// values. Both wires carry a label: the term is nonzero at some y, whose guard
// puts a label of L at α; and the two-wired tensor, which the nonzero term
// restricts, is nonzero (RestrictionNonzero), which it is only at a choice
// putting a label of the middle wire at δ.
var twoWirePrice = twoWirePriceThm{family.Add(registry.ProofEntry{
	Name: "twoWirePrice",
	Key:  "prop_f93e325c79651d73",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m α β Q:num. " +
			"∀a b c:B. " +
			"∀L:set(num → num). " +
			"∀G D:set(num). " +
			"∀P C:(num → num → num → A). " +
			"∀E:(num → num → num → num → A).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"α ≠ β",
			"V.labels(m) = number_labels(Q)",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ M",
			"p(α) = a",
			"p(β) = b",
			"a ∈ M",
			"b ∈ M",
			"c ∈ M",
			"finite(L)",
			"finite(G)",
			"D ⊆ G",
			"∀x y z:num. P(x, y, z) ∈ R.carrier ∧ C(x, y, z) ∈ R.carrier",
			"∀i r s j:num. E(i, r, s, j) = module_sum(R.add, R.zero, G, λg:num. P(j, r, g) * C(i, g, s))",
			"∀i g:num. ∀x:(num → num). x ∈ L ∧ g ∈ G ∧ g ∉ D ⇒ C(i, g, x(0)) = R.zero",
			"∃y:(num → num → num). («term»(V, m, α, β, Q, L, E)).coeff(y) ≠ R.zero",
		},
		Conclusion: "H(site_group(R, «term»(V, m, α, β, Q, L, E), λi:num. COND(i = m, c, p(i)))) ≤ " +
			"H(site_group(R, V, λi:num. COND(i = m, b, p(i)))) + " +
			"price_distance(R, H, a, c) * log(&(card(L))) / log(&2) + " +
			"price_distance(R, H, c, b) * log(&(card(D))) / log(&2)",
		Abbrev: Abbrev{
			// The term placed with m at c.
			{Name: "placedTerm", Text: "site_group(R, " +
				"    «term»(V, m, α, β, Q, L, E), " +
				"    λi:num. COND(i = m, c, p(i)))"},
			// The labels of the middle values; V with the wire α–γ carrying L, then
			// the wire δ–β carrying them, γ and δ two fresh indices; and the wired
			// placing, γ and δ at c, m at b.
			{Name: "middle", Text: "{number_label(e) | e:num | e ∈ D}"},
			{Name: "inner", Text: "«wired»(V, α, γ, L)"},
			{Name: "wires", Text: "«wired»(«inner», δ, β, «middle»)"},
			{Name: "placing", Text: "λi:num. COND(i = γ ∨ i = δ, c, COND(i = m, p(β), p(i)))"},
		},
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		m, α, β, Q *Expr[Nat],
		a, b, c *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		G, D *Expr[Set[Nat]],
		P, C *Expr[Fun3[Nat, Nat, Nat, A]],
		E *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, A]]],
		prices, twoSites, onI, mInI, αOut, βOut, αβ, mLabels, others, atA, atB, aIn, bIn, cIn, finiteL,
		finiteG, inG, factorsIn, factoring, vanishing, nonzero Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		ringOps := arg.TermAs[module_record.RingOps[A]]("R")
		zero := arg.TermAs[Nat]("0")
		label := arg.TermAs[Fun[Nat, Fun[Nat, Nat]]]("number_label")
		middleLabels := arg.TermAs[Set[Fun[Nat, Nat]]]("«middle»")
		term := arg.TermAs[site_tensor.SiteTensor[A, Nat]]("«term»(V, m, α, β, Q, L, E)")
		moved := arg.TermAs[Fun[Nat, B]]("λi:num. COND(i = m, c, p(i))")

		tensor := arg.Conjuncts(
			arg.Unfolded(onI, site_tensor.SiteTensorOnDef),
			"I is finite",
			"V has finitely many labels at each index",
			"an index outside I carries the one label λk. 0",
			"V's coefficients at its choices of labels lie in the ring",
			"and vanish at every other choice")
		finiteI, outside := tensor[0], tensor[2]
		withEnds := arg.Have(
			"I with the wire's ends is finite",
			"finite(I ∪ {α, β})",
			By(
				finiteI,
				finite_set.FiniteUnion.At(I, arg.TermAs[Set[Nat]]("{α, β}")),
				finite_set.FiniteInsert.At(α, arg.TermAs[Set[Nat]]("{β}")),
				finite_set.FiniteSing.At(β)))
		γ, δ, fresh := arg.Unpack2As[Nat, Nat](
			GroupPremises(withEnds, At(num_segment.FiniteMissesTwo, arg.TermAs[Set[Nat]]("I ∪ {α, β}"))),
			"γ",
			"δ")
		apart := arg.Have(
			"γ and δ lie outside I and apart from α, β and each other",
			"γ ∉ I ∧ δ ∉ I ∧ γ ≠ α ∧ γ ≠ β ∧ δ ≠ α ∧ δ ≠ β ∧ γ ≠ δ ∧ β ∉ I ∪ {α, γ} ∧ δ ∉ I ∪ {α, γ}",
			BySets(fresh, βOut, αβ))
		placing := arg.TermAs[Fun[Nat, B]]("«placing»")
		ends := arg.Have(
			"the wired placing puts α at a, γ and δ at c, β at b",
			"«placing»(α) = a ∧ «placing»(γ) = c ∧ «placing»(δ) = c ∧ «placing»(β) = b",
			By(atA, atB, apart, mInI, αOut, βOut))
		onIndices := arg.Have(
			"and the indices of I where V with m at b sits",
			"∀i:num. i ∈ I ⇒ «placing»(i) = COND(i = m, b, p(i))",
			By(atB, apart))
		endsInM := arg.Have(
			"so the four ends sit at sites of M",
			"«placing»(α) ∈ M ∧ «placing»(β) ∈ M ∧ «placing»(γ) ∈ M ∧ «placing»(δ) ∈ M",
			By(Normalized, ends, aIn, bIn, cIn))
		indicesInM := arg.Have(
			"and so do the indices of I, m at b and the others where p puts them",
			"∀i:num. i ∈ I ⇒ «placing»(i) ∈ M",
			By(onIndices, others, bIn))
		sitesInM := arg.Have(
			"so the indices and the ends sit at sites of M",
			"image(«placing», I) ⊆ M ∧ "+
				"image(«placing», I ∪ {α, γ}) ⊆ M ∧ "+
				"image(«placing», I ∪ {α, β, γ, δ}) ⊆ M",
			BySets(indicesInM, endsInM))
		finitePlaces := arg.Have(
			"the indices with the four ends land at finitely many sites",
			"finite(image(«placing», I ∪ {α, β, γ, δ}))",
			By(
				finiteI,
				finite_set.FiniteImage.At(placing, arg.TermAs[Set[Nat]]("I ∪ {α, β, γ, δ}")),
				finite_set.FiniteUnion.At(I, arg.TermAs[Set[Nat]]("{α, β, γ, δ}")),
				finite_set.FiniteInsert.At(α, arg.TermAs[Set[Nat]]("{β, γ, δ}")),
				finite_set.FiniteInsert.At(β, arg.TermAs[Set[Nat]]("{γ, δ}")),
				finite_set.FiniteInsert.At(γ, arg.TermAs[Set[Nat]]("{δ}")),
				finite_set.FiniteSing.At(δ)))

		// The middle wire: one label for each middle value.
		oneToOne := arg.Have(
			"number_label is one-to-one on the middle values",
			"injective_on(D, number_label)",
			Unfold(functions.InjectiveOnDef),
			Derive(func(d *Argument) {
				x, y := d.FixAs[Nat](), d.FixAs[Nat]()
				same := d.Assume()
				d.Show(
					"at place 0 the two equal labels hold x and y, so x = y",
					By(same, site_tensor.NumberLabelDef.At(x, zero), site_tensor.NumberLabelDef.At(y, zero)))
			}))
		counts := arg.Have(
			"so the middle wire carries finitely many labels, as many as the middle values, which lie in G",
			"finite(«middle») ∧ card(«middle») = card(D)",
			By(
				finiteG,
				inG,
				finite_set.FiniteSubset.At(D, G),
				oneToOne,
				set_image.SimpleImage.At(label, D),
				finite_set.FiniteImage.At(label, D),
				cardinality.CardImageInj.At(label, D)))

		// The term is nonzero at y, and its guard there puts a label of L at α.
		y, atY := arg.UnpackAs[Op[Nat]](nonzero, "y")
		nonemptyL := arg.Have(
			"at y the term's guard puts a label of L at α, so L has a label",
			"L ≠ ∅",
			BySets(atY))

		entriesIn := arg.Have(
			"every entry, a finite sum over G of products of values of P and C, lies in the ring",
			"∀i r s j:num. E(i, r, s, j) ∈ R.carrier",
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				r := d.FixAs[Nat]("r")
				s := d.FixAs[Nat]("s")
				j := d.FixAs[Nat]("j")
				d.Show(
					"a finite sum of products of members of the ring",
					By(
						factoring.At(i, r, s, j),
						finiteG,
						factorsIn,
						comm_ring.MulIn.Read(ring),
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ring)).At(
							G, d.TermAs[Fun[Nat, A]]("λg:num. P(j, r, g) * C(i, g, s)"))))
			}))
		factored := arg.Have(
			"E is the sum through the middle values",
			"E = "+
				"(λi:num. λr:num. λs:num. λj:num. module_sum(R.add, R.zero, G, λg:num. P(j, r, g) * C(i, g, s)))",
			By(factoring))
		restricted := arg.Have(
			"with m at c the term is a restriction of V with m at b and the two wires",
			"site_restriction(R, "+
				"    image(«placing», I ∪ {α, β, γ, δ}), "+
				"    «placedTerm», "+
				"    site_group(R, «wires», «placing»))",
			factored.Rw(),
			By(
				onI,
				mInI,
				αOut,
				βOut,
				αβ,
				fresh,
				mLabels,
				finiteL,
				finiteG,
				inG,
				factorsIn,
				vanishing,
				Read(placed_networks.ExteriorTermTwoWires, ring).At(I, V, p, m, α, β, γ, δ, Q, c, L, G, D, P, C)))
		termOn := arg.Have(
			"the term is a tensor on I and the wire's ends",
			"site_tensor_on(R, I ∪ {α, β}, «term»(V, m, α, β, Q, L, E))",
			By(
				onI,
				mInI,
				αOut,
				βOut,
				finiteL,
				entriesIn,
				Read(placed_networks.ExteriorTermOn, ring).At(I, V, m, α, β, Q, L, E)))
		movedNonzero := arg.Have(
			"nonzero at y, the term is nonzero placed with m at c",
			"∃z:(B → num → num). «placedTerm».coeff(z) ≠ R.zero",
			By(
				site_tensor.OnOutside.Read(termOn),
				site_tensor.OnOffChoiceZero.Read(termOn),
				atY,
				At(index_placement.GroupNonzero, ringOps, arg.TermAs[Set[Nat]]("I ∪ {α, β}"), term, moved, y)))
		cheaper := arg.Have(
			"a restriction with a nonzero coefficient costs no more than what it restricts",
			"H(«placedTerm») ≤ H(site_group(R, «wires», «placing»))",
			By(
				prices,
				finitePlaces,
				sitesInM,
				twoSites,
				restricted,
				movedNonzero,
				Read(spectral_prices.PriceRestriction, ring).At(
					M,
					H,
					arg.TermAs[Set[B]]("image(«placing», I ∪ {α, β, γ, δ})"),
					arg.TermAs[site_tensor.SiteTensor[A, B]]("«placedTerm»"),
					arg.TermAs[site_tensor.SiteTensor[A, B]]("site_group(R, «wires», «placing»)"))))

		wiresNonzero := arg.Have(
			"the two-wired tensor restricts to the nonzero placed term, so it is nonzero too",
			"∃z:(B → num → num). site_group(R, «wires», «placing»).coeff(z) ≠ R.zero",
			By(
				restricted,
				movedNonzero,
				Read(site_tensor.RestrictionNonzero, ring).At(
					arg.TermAs[Set[B]]("image(«placing», I ∪ {α, β, γ, δ})"),
					arg.TermAs[site_tensor.SiteTensor[A, B]]("«placedTerm»"),
					arg.TermAs[site_tensor.SiteTensor[A, B]]("site_group(R, «wires», «placing»)"))))
		z, atZ := arg.UnpackAs[Fun2[B, Nat, Nat]](wiresNonzero, "z")
		middleLabel := arg.Have(
			"where the two-wired tensor is nonzero, its middle wire's end δ carries one of the wire's labels",
			"∃x:(num → num). x ∈ «middle»",
			By(
				Normalized,
				atZ,
				site_tensor.SiteCoeffDef,
				index_placement.GroupNonzeroConverse.At(
					ringOps, arg.TermAs[site_tensor.SiteTensor[A, Nat]]("«wires»"), placing, z)))
		middleNonempty := arg.Have(
			"so the middle wire carries at least one label",
			"«middle» ≠ ∅",
			BySets(middleLabel))

		vNonzero := arg.Have(
			"the term is nonzero at y, so V is not zero",
			"∃z:(num → num → num). V.coeff(z) ≠ R.zero",
			By(entriesIn, atY, Read(placed_networks.ExteriorTermNonzero, ring).At(V, m, α, β, Q, L, E, y)))
		innerOn := arg.Have(
			"V with the wire α–γ adjoined is a tensor on I and the wire's ends",
			"site_tensor_on(R, I ∪ {α, γ}, «inner»)",
			By(onI, αOut, apart, finiteL, Read(placed_networks.WiredOn, ring).At(I, V, α, γ, L)))
		innerNonzero := arg.Have(
			"V is nonzero and the wire has labels, so V with the wire adjoined is nonzero",
			"∃z:(num → num → num). «inner».coeff(z) ≠ R.zero",
			By(onI, αOut, apart, nonemptyL, vNonzero, At(placed_networks.WiredNonzero, ringOps, I, V, α, γ, L)))
		innerPrice := arg.Have(
			"the wire α–γ adds the distance between the sites of its ends times log₂ of its number of labels",
			"H(site_group(R, «inner», «placing»)) = "+
				"H(site_group(R, V, «placing»)) + "+
				"price_distance(R, H, «placing»(α), «placing»(γ)) * log(&(card(L))) / log(&2)",
			By(
				prices,
				twoSites,
				onI,
				vNonzero,
				αOut,
				apart,
				finiteL,
				nonemptyL,
				sitesInM,
				endsInM,
				Read(placed_networks.WiredPrice, R).At(M, H, I, V, α, γ, L, placing)))
		outerPrice := arg.Have(
			"the wire δ–β adds the distance between the sites of its ends "+
				"times log₂ of its number of labels, the number of middle values",
			"H(site_group(R, «wires», «placing»)) = "+
				"H(site_group(R, «inner», «placing»)) + "+
				"price_distance(R, H, «placing»(δ), «placing»(β)) * log(&(card(D))) / log(&2)",
			By(
				prices,
				twoSites,
				innerOn,
				innerNonzero,
				apart,
				counts,
				middleNonempty,
				sitesInM,
				endsInM,
				Read(placed_networks.WiredPrice, R).At(
					M,
					H,
					arg.TermAs[Set[Nat]]("I ∪ {α, γ}"),
					arg.TermAs[site_tensor.SiteTensor[A, Nat]]("«inner»"),
					δ,
					β,
					middleLabels,
					placing)))
		sameV := arg.Have(
			"on I the wired placing is p with m at b",
			"site_group(R, V, «placing») = site_group(R, V, λi:num. COND(i = m, b, p(i)))",
			By(
				outside,
				onIndices,
				At(
					index_placement.GroupCongruence,
					ringOps,
					I,
					V,
					placing,
					arg.TermAs[Fun[Nat, B]]("λi:num. COND(i = m, b, p(i))"))))
		arg.Show(
			"the term with m at c costs at most V with m at b and the two wires, from a to c and from c to b",
			By(cheaper, innerPrice, outerPrice, sameV, ends))
	}),
})}

// --- The exterior split's two terms, their new index at c or at an end -----

// ExteriorFirstPrice — the first term of the exterior split, its new index at c, costs at most V with m at b plus a wire a–c of degree l and a wire c–b of degree l + 1.
// Its entry, that of D_j L_i, factors through the masks below 2^Q as the
// contraction D_j times the creation L_i, and the creation from a label of
// degree l adds one digit, so it vanishes off the masks of degree l + 1: the
// first term is a two-wire term whose middle values are those binomial(Q, l + 1)
// masks (twoWirePrice).
var ExteriorFirstPrice = exteriorFirstPriceThm{family.Add(registry.ProofEntry{
	Name: "ExteriorFirstPrice",
	Key:  "prop_acf7d6573e03cb83",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m α β Q l:num. " +
			"∀a b c:B.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"α ≠ β",
			"V.labels(m) = number_labels(Q)",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ M",
			"p(α) = a",
			"p(β) = b",
			"a ∈ M",
			"b ∈ M",
			"c ∈ M",
			"∃y:(num → num → num). («first»(V, m, α, β, Q, l)).coeff(y) ≠ R.zero",
		},
		Conclusion: "H(site_group(R, «first»(V, m, α, β, Q, l), λi:num. COND(i = m, c, p(i)))) ≤ " +
			"H(site_group(R, V, λi:num. COND(i = m, b, p(i)))) + " +
			"price_distance(R, H, a, c) * log(&(binomial(Q, l))) / log(&2) + " +
			"price_distance(R, H, c, b) * log(&(binomial(Q, l + 1))) / log(&2)",
		Abbrev: Abbrev{
			// The masks of degree l + 1, where the creation from a label of degree l lands.
			{Name: "upper", Text: "{e:num | e < nat_pow(2, Q) ∧ card(exterior_mask(Q, e)) = l + 1}"},
		},
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		m, α, β, Q, l *Expr[Nat],
		a, b, c *Expr[B],
		prices, twoSites, onI, mInI, αOut, βOut, αβ, mLabels, others, atA, atB, aIn, bIn, cIn, nonzero Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		ringOps := arg.TermAs[module_record.RingOps[A]]("R")
		zero := arg.TermAs[Nat]("0")
		level := arg.TermAs[Set[Fun[Nat, Nat]]]("«level»(Q, l)")
		masks := arg.TermAs[Set[Nat]]("{g:num | g < nat_pow(2, Q)}")
		upper := arg.TermAs[Set[Nat]]("«upper»")
		finiteMasks := num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("nat_pow(2, Q)"))

		upperIn := arg.Have(
			"the masks of degree l + 1 are among the finitely many masks below 2^Q",
			"«upper» ⊆ {g:num | g < nat_pow(2, Q)} ∧ finite(«upper»)",
			BySets(finiteMasks, finite_set.FiniteSubset.At(upper, masks)))
		counts := arg.Have(
			"the labels of degree l are binomial(Q, l) in number, the masks of degree l + 1 binomial(Q, l + 1)",
			"finite(«level»(Q, l)) ∧ card(«level»(Q, l)) = binomial(Q, l) ∧ card(«upper») = binomial(Q, l + 1)",
			By(
				At(placed_networks.ExteriorLevelCard, Q, l),
				At(exterior_basis.MaskLevelCard, Q, arg.TermAs[Nat]("l + 1"))))
		createVanishes := arg.Have(
			"from a label of degree l the creation adds one digit: off the masks of degree l + 1 it vanishes",
			Statement{
				Binders: "∀i g:num. ∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ «level»(Q, l)",
					"g < nat_pow(2, Q)",
					"g ∉ «upper»",
				},
				Conclusion: "exterior_create(R, Q, i, g, x(0)) = R.zero",
			},
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				g := d.FixAs[Nat]("g")
				d.FixAs[Fun[Nat, Nat]]("x")
				given := d.Assume()
				e, eLevel := d.ObtainAs[Nat](
					"x is the label of a mask e below 2^Q with l digits",
					"∃e:num. (e < nat_pow(2, Q) ∧ card(exterior_mask(Q, e)) = l) ∧ x = number_label(e)",
					BySets(given))
				d.Show(
					"were the creation nonzero, g would have one digit more than e",
					By(
						Normalized,
						given,
						eLevel,
						site_tensor.NumberLabelDef.At(e, zero),
						exterior_basis.CreateRaisesDegree.At(ringOps, Q, i, g, e)))
			}))
		arg.Show(
			"the first term is the two-wire term whose factors are the contraction "+
				"D_j and the creation L_i, through the masks of degree l + 1",
			By(
				prices,
				twoSites,
				onI,
				mInI,
				αOut,
				βOut,
				αβ,
				mLabels,
				others,
				atA,
				atB,
				aIn,
				bIn,
				cIn,
				counts,
				upperIn,
				createVanishes,
				nonzero,
				finiteMasks,
				Read(exterior_basis.CreateContractIn, ring),
				Read(twoWirePrice, R).At(
					M,
					H,
					I,
					V,
					p,
					m,
					α,
					β,
					Q,
					a,
					b,
					c,
					level,
					masks,
					upper,
					arg.TermAs[Fun3[Nat, Nat, Nat, A]]("λj:num. λr:num. λg:num. exterior_contract(R, Q, j, r, g)"),
					arg.TermAs[Fun3[Nat, Nat, Nat, A]]("λi:num. λg:num. λs:num. exterior_create(R, Q, i, g, s)"),
					arg.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, A]]]("λi:num. λr:num. λs:num. λj:num. "+
						"    module_sum(R.add, "+
						"        R.zero, "+
						"        {g:num | g < nat_pow(2, Q)}, "+
						"        λg:num. exterior_contract(R, Q, j, r, g) * exterior_create(R, Q, i, g, s))"))))
	}),
})}

// secondFromEnd — the second term read from β: with the wire's ends
// exchanged, the second term of the exterior split is the term at the entries
// of L_i D_j transposed, its new index sitting with β (ExteriorTermSwap).
var secondFromEnd = secondFromEndThm{family.Add(registry.ProofEntry{
	Name: "secondFromEnd",
	Key:  "prop_d677bfbd03135174",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀V:site_tensor(A, num). ∀m α β Q l:num.",
		Conclusion: "«second»(V, m, α, β, Q, l) = «term»(V, m, β, α, Q, «level»(Q, l), «transposed»)",
	}, func(
		arg *Argument,
		R *Expr[module_record.RingOps[A]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		m, α, β, Q, l *Expr[Nat],
	) {
		arg.Show(
			"exchanging the wire's ends changes the term only by transposing its entries",
			By(placed_networks.ExteriorTermSwap.At(
				R,
				V,
				m,
				α,
				β,
				Q,
				arg.TermAs[Set[Fun[Nat, Nat]]]("«level»(Q, l)"),
				arg.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, A]]]("λi:num. λr:num. λs:num. λj:num. "+
					"    module_sum(R.add, "+
					"        R.zero, "+
					"        {g:num | g < nat_pow(2, Q)}, "+
					"        λg:num. exterior_create(R, Q, i, r, g) * exterior_contract(R, Q, j, g, s))"))))
	}),
})}

// ExteriorSecondPrice — the second term of the exterior split, its new index at c, costs at most V with m at a plus a wire a–c of degree l − 1 and a wire c–b of degree l.
// Read with the wire's ends exchanged (secondFromEnd) its entry, that of L_i D_j,
// is a sum over the masks below 2^Q of the contraction D_j from the label at α
// times the creation L_i onto the label at β, the two commuting in the ring;
// onto a label of degree l the creation adds one digit, so it vanishes from
// the masks off degree l − 1. So the second term is a two-wire term between β
// and α whose middle values are those binomial(Q, l − 1) masks (twoWirePrice),
// V's index m at the site a of α, and the wire prices are symmetric.
var ExteriorSecondPrice = exteriorSecondPriceThm{family.Add(registry.ProofEntry{
	Name: "ExteriorSecondPrice",
	Key:  "prop_182cfcc6bfd7c0ae",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m α β Q l:num. " +
			"∀a b c:B.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"α ≠ β",
			"V.labels(m) = number_labels(Q)",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ M",
			"p(α) = a",
			"p(β) = b",
			"a ∈ M",
			"b ∈ M",
			"c ∈ M",
			"∃y:(num → num → num). («second»(V, m, α, β, Q, l)).coeff(y) ≠ R.zero",
		},
		Conclusion: "H(site_group(R, «second»(V, m, α, β, Q, l), λi:num. COND(i = m, c, p(i)))) ≤ " +
			"H(site_group(R, V, λi:num. COND(i = m, a, p(i)))) + " +
			"price_distance(R, H, a, c) * log(&(binomial(Q, l - 1))) / log(&2) + " +
			"price_distance(R, H, c, b) * log(&(binomial(Q, l))) / log(&2)",
		Abbrev: Abbrev{
			// The masks of degree l − 1, where the creation onto a label of degree l starts.
			{Name: "lower", Text: "{e:num | e < nat_pow(2, Q) ∧ card(exterior_mask(Q, e)) = l - 1}"},
		},
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		m, α, β, Q, l *Expr[Nat],
		a, b, c *Expr[B],
		prices, twoSites, onI, mInI, αOut, βOut, αβ, mLabels, others, atA, atB, aIn, bIn, cIn, nonzero Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		ringOps := arg.TermAs[module_record.RingOps[A]]("R")
		zero := arg.TermAs[Nat]("0")
		level := arg.TermAs[Set[Fun[Nat, Nat]]]("«level»(Q, l)")
		masks := arg.TermAs[Set[Nat]]("{g:num | g < nat_pow(2, Q)}")
		lower := arg.TermAs[Set[Nat]]("«lower»")
		finiteMasks := num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("nat_pow(2, Q)"))

		lowerIn := arg.Have(
			"the masks of degree l − 1 are among the finitely many masks below 2^Q",
			"«lower» ⊆ {g:num | g < nat_pow(2, Q)} ∧ finite(«lower»)",
			BySets(finiteMasks, finite_set.FiniteSubset.At(lower, masks)))
		counts := arg.Have(
			"the labels of degree l are binomial(Q, l) in number, the masks of degree l − 1 binomial(Q, l − 1)",
			"finite(«level»(Q, l)) ∧ card(«level»(Q, l)) = binomial(Q, l) ∧ card(«lower») = binomial(Q, l - 1)",
			By(
				At(placed_networks.ExteriorLevelCard, Q, l),
				At(exterior_basis.MaskLevelCard, Q, arg.TermAs[Nat]("l - 1"))))
		createVanishes := arg.Have(
			"onto a label of degree l the creation adds one digit: from the masks off degree l − 1 it vanishes",
			Statement{
				Binders: "∀i g:num. ∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ «level»(Q, l)",
					"g < nat_pow(2, Q)",
					"g ∉ «lower»",
				},
				Conclusion: "exterior_create(R, Q, i, x(0), g) = R.zero",
			},
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				g := d.FixAs[Nat]("g")
				d.FixAs[Fun[Nat, Nat]]("x")
				given := d.Assume()
				e, eLevel := d.ObtainAs[Nat](
					"x is the label of a mask e below 2^Q with l digits",
					"∃e:num. (e < nat_pow(2, Q) ∧ card(exterior_mask(Q, e)) = l) ∧ x = number_label(e)",
					BySets(given))
				d.Show(
					"were the creation nonzero, e would have one digit more than g, so g would have l − 1",
					By(
						Normalized,
						given,
						eLevel,
						site_tensor.NumberLabelDef.At(e, zero),
						exterior_basis.CreateRaisesDegree.At(ringOps, Q, i, e, g),
						nat_monus.AddSubCancel.At(d.TermAs[Nat]("card(exterior_mask(Q, g))"), d.TermAs[Nat]("1"))))
			}))
		commuted := arg.Have(
			"under the sum over the masks the creation and the contraction commute",
			"∀i r s j:num. "+
				"    module_sum(R.add, "+
				"        R.zero, "+
				"        {g:num | g < nat_pow(2, Q)}, "+
				"        λg:num. exterior_create(R, Q, i, s, g) * exterior_contract(R, Q, j, g, r)) = "+
				"    module_sum(R.add, "+
				"        R.zero, "+
				"        {g:num | g < nat_pow(2, Q)}, "+
				"        λg:num. exterior_contract(R, Q, j, g, r) * exterior_create(R, Q, i, s, g))",
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				r := d.FixAs[Nat]("r")
				s := d.FixAs[Nat]("s")
				j := d.FixAs[Nat]("j")
				products := d.Have(
					"the two entries, members of the ring, commute",
					"∀g:num. "+
						"    exterior_create(R, Q, i, s, g) * exterior_contract(R, Q, j, g, r) = "+
						"    exterior_contract(R, Q, j, g, r) * exterior_create(R, Q, i, s, g)",
					Derive(func(e *Argument) {
						g := e.FixAs[Nat]("g")
						e.Show(
							"in a commutative ring",
							ByArith(
								ring,
								Read(exterior_basis.CreateContractIn, ring).At(Q, i, s, g),
								Read(exterior_basis.CreateContractIn, ring).At(Q, j, g, r)))
					}))
				d.Show(
					"term by term",
					By(products, finite_sum.ModuleSumCongruence))
			}))
		readBackwards := arg.Have(
			"read between β and α, the wire's ends are distinct "+
				"and the term is nonzero where the second term is",
			"β ≠ α ∧ "+
				"(∃y:(num → num → num). «term»(V, m, β, α, Q, «level»(Q, l), «transposed»).coeff(y) ≠ R.zero)",
			Simp(Rev(secondFromEnd)),
			By(αβ, nonzero))
		backwardsPrice := arg.Have(
			"so, a two-wire term whose middle values are the masks of degree "+
				"l − 1, it costs at most V with m at a and the wires b–c and c–a",
			"H(site_group(R, "+
				"        «term»(V, m, β, α, Q, «level»(Q, l), «transposed»), "+
				"        λi:num. COND(i = m, c, p(i)))) ≤ "+
				"H(site_group(R, V, λi:num. COND(i = m, a, p(i)))) + "+
				"price_distance(R, H, b, c) * log(&(binomial(Q, l))) / log(&2) + "+
				"price_distance(R, H, c, a) * log(&(binomial(Q, l - 1))) / log(&2)",
			By(
				prices,
				twoSites,
				onI,
				mInI,
				αOut,
				βOut,
				readBackwards,
				mLabels,
				others,
				atA,
				atB,
				aIn,
				bIn,
				cIn,
				counts,
				lowerIn,
				createVanishes,
				commuted,
				finiteMasks,
				Read(exterior_basis.CreateContractIn, ring),
				Read(twoWirePrice, R).At(
					M,
					H,
					I,
					V,
					p,
					m,
					β,
					α,
					Q,
					b,
					a,
					c,
					level,
					masks,
					lower,
					arg.TermAs[Fun3[Nat, Nat, Nat, A]]("λj:num. λr:num. λg:num. exterior_contract(R, Q, j, g, r)"),
					arg.TermAs[Fun3[Nat, Nat, Nat, A]]("λi:num. λg:num. λs:num. exterior_create(R, Q, i, s, g)"),
					arg.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, A]]]("«transposed»"))))
		symmetric := arg.Have(
			"the wire from c to b costs what the one from b to c does, and so for c and a",
			"price_distance(R, H, c, b) = price_distance(R, H, b, c) ∧ "+
				"price_distance(R, H, c, a) = price_distance(R, H, a, c)",
			By(
				spectral_prices.PriceDistanceSym.At(ringOps, H, b, c),
				spectral_prices.PriceDistanceSym.At(ringOps, H, a, c)))
		arg.Show(
			"the two wires' prices, summed in the other order",
			Simp(Fwd(secondFromEnd), Fwd(symmetric)),
			ByArith(arg.Simplified(backwardsPrice, Fwd(symmetric))))
	}),
})}

// ExteriorFirstPriceAtStart — the first term of the exterior split, its new index at a, costs at most V with m at a plus the wire a–b of degree l.
// The first term is the term of the split on the labels of degree l, finitely
// many and binomial(Q, l) in number (ExteriorLevelCard), at the entries of D_j L_i,
// which lie in the ring (ExteriorSplitEntriesIn); with its new index at the wire's end
// α it costs at most V plus the wire (oneWirePrice).
var ExteriorFirstPriceAtStart = exteriorFirstPriceAtStartThm{family.Add(registry.ProofEntry{
	Name: "ExteriorFirstPriceAtStart",
	Key:  "prop_da197c99b57ca687",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m α β Q l:num. " +
			"∀a b:B.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"α ≠ β",
			"V.labels(m) = number_labels(Q)",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ M",
			"p(α) = a",
			"p(β) = b",
			"a ∈ M",
			"b ∈ M",
			"∃y:(num → num → num). («first»(V, m, α, β, Q, l)).coeff(y) ≠ R.zero",
		},
		Conclusion: "H(site_group(R, «first»(V, m, α, β, Q, l), λi:num. COND(i = m, a, p(i)))) ≤ " +
			"H(site_group(R, V, λi:num. COND(i = m, a, p(i)))) + " +
			"price_distance(R, H, a, b) * log(&(binomial(Q, l))) / log(&2)",
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		m, α, β, Q, l *Expr[Nat],
		a, b *Expr[B],
		prices, twoSites, onI, mInI, αOut, βOut, αβ, mLabels, others, atA, atB, aIn, bIn, nonzero Fact,
	) {
		counts := arg.Conjuncts(
			At(placed_networks.ExteriorLevelCard, Q, l),
			"the labels of degree l are finitely many",
			"binomial(Q, l) of them")
		arg.Show(
			"the first term is the term on the labels of degree "+
				"l at the entries of D_j L_i, which lie in the ring",
			By(
				prices,
				twoSites,
				onI,
				mInI,
				αOut,
				βOut,
				αβ,
				mLabels,
				counts[0],
				Read(placed_networks.ExteriorSplitEntriesIn, integral_domain.Ring.Read(R)),
				others,
				atA,
				atB,
				aIn,
				bIn,
				nonzero,
				counts[1],
				Read(oneWirePrice, R).At(
					M,
					H,
					I,
					V,
					p,
					m,
					α,
					β,
					Q,
					arg.TermAs[Set[Fun[Nat, Nat]]]("«level»(Q, l)"),
					arg.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, A]]]("λi:num. λr:num. λs:num. λj:num. "+
						"    module_sum(R.add, "+
						"        R.zero, "+
						"        {g:num | g < nat_pow(2, Q)}, "+
						"        λg:num. exterior_contract(R, Q, j, r, g) * exterior_create(R, Q, i, g, s))"),
					a,
					b)))
	}),
})}

// ExteriorSecondPriceAtEnd — the second term of the exterior split, its new index at b, costs at most V with m at b plus the wire a–b of degree l.
// Read with the wire's ends exchanged, the second term is the term of the
// split whose new index sits with β, at the entries of L_i D_j transposed
// (secondFromEnd); those lie in the ring (ExteriorSplitEntriesIn), and the labels of degree
// l are finitely many and binomial(Q, l) in number (ExteriorLevelCard). With its new
// index at the wire's end β, at b, the term costs at most V plus the wire from
// b to a (oneWirePrice), whose length is the distance from a to b.
var ExteriorSecondPriceAtEnd = exteriorSecondPriceAtEndThm{family.Add(registry.ProofEntry{
	Name: "ExteriorSecondPriceAtEnd",
	Key:  "prop_9a95af44fd3c5d76",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m α β Q l:num. " +
			"∀a b:B.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"α ≠ β",
			"V.labels(m) = number_labels(Q)",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ M",
			"p(α) = a",
			"p(β) = b",
			"a ∈ M",
			"b ∈ M",
			"∃y:(num → num → num). («second»(V, m, α, β, Q, l)).coeff(y) ≠ R.zero",
		},
		Conclusion: "H(site_group(R, «second»(V, m, α, β, Q, l), λi:num. COND(i = m, b, p(i)))) ≤ " +
			"H(site_group(R, V, λi:num. COND(i = m, b, p(i)))) + " +
			"price_distance(R, H, a, b) * log(&(binomial(Q, l))) / log(&2)",
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		m, α, β, Q, l *Expr[Nat],
		a, b *Expr[B],
		prices, twoSites, onI, mInI, αOut, βOut, αβ, mLabels, others, atA, atB, aIn, bIn, nonzero Fact,
	) {
		ringOps := arg.TermAs[module_record.RingOps[A]]("R")
		level := arg.TermAs[Set[Fun[Nat, Nat]]]("«level»(Q, l)")
		transposed := arg.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, A]]]("«transposed»")
		nonzeroSwapped := arg.Have(
			"read from β the second term is the term at the transposed entries, so that term is nonzero",
			"∃y:(num → num → num). («term»(V, m, β, α, Q, «level»(Q, l), «transposed»)).coeff(y) ≠ R.zero",
			Simp(Rev(secondFromEnd)),
			By(nonzero))
		counts := arg.Conjuncts(
			At(placed_networks.ExteriorLevelCard, Q, l),
			"the labels of degree l are finitely many",
			"binomial(Q, l) of them")
		apart := arg.Have(
			"the wire's ends, named the other way round, are distinct",
			"β ≠ α",
			By(αβ))
		bound := arg.Have(
			"with its new index at the wire's end β, at b, the second "+
				"term costs at most V with m at b plus the wire from b to a",
			"H(site_group(R, «second»(V, m, α, β, Q, l), λi:num. COND(i = m, b, p(i)))) ≤ "+
				"H(site_group(R, V, λi:num. COND(i = m, b, p(i)))) + "+
				"price_distance(R, H, b, a) * log(&(card(«level»(Q, l)))) / log(&2)",
			Simp(Fwd(secondFromEnd)),
			By(
				prices,
				twoSites,
				onI,
				mInI,
				βOut,
				αOut,
				apart,
				mLabels,
				counts[0],
				Read(placed_networks.ExteriorSplitEntriesIn, integral_domain.Ring.Read(R)),
				others,
				atB,
				atA,
				bIn,
				aIn,
				nonzeroSwapped,
				Read(oneWirePrice, R).At(M, H, I, V, p, m, β, α, Q, level, transposed, b, a)))
		arg.Show(
			"the wire from b to a is the wire from a to b, and its binomial(Q, l) labels are those of degree l",
			By(bound, spectral_prices.PriceDistanceSym.At(ringOps, H, a, b), counts[1]))
	}),
})}

// --- One split of the index m ----------------------------------------------

// ExteriorSplitBound — one split of the index m: a nonzero tensor V whose index m carries
// the labels 0, …, Q − 1, placed by p at sites of a finite S, costs with the
// wire of degree l between two fresh indices α and β adjoined at most c plus
// the price of a bit shared by S, when both terms of the exterior split,
// placed by p, cost at most c where they are nonzero. The wired tensor costs V
// plus the wire's length times log₂ of its dimension binomial(Q, l)
// (WiredPrice, ExteriorLevelCard); it is the sum of the two terms (ExteriorSplitSum), so
// placed it is the sum of the placed terms (GroupSum), which have its labels;
// a sum of two tensors on S that each cost at most c where nonzero costs at
// most c plus a bit (PriceSum). A term that vanishes everywhere vanishes
// placed, and the placed wired tensor is nonzero, being the placing of a
// nonzero tensor on I ∪ {α, β} (WiredNonzero, WiredProduct, GroupNonzero).
var ExteriorSplitBound = exteriorSplitBoundThm{family.Add(registry.ProofEntry{
	Name: "ExteriorSplitBound",
	Key:  "prop_b606e4a23cfa17ea",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m α β Q l:num. " +
			"∀c:real.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"finite(S)",
			"S ⊆ M",
			"∃e f:B. e ∈ S ∧ f ∈ S ∧ e ≠ f",
			"site_tensor_on(R, I, V)",
			"∃y:(num → num → num). V.coeff(y) ≠ R.zero",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"V.labels(m) = number_labels(Q)",
			"l ≤ Q",
			"image(p, I ∪ {α, β}) ⊆ S",
			"(∃y:(num → num → num). «first»(V, m, α, β, Q, l).coeff(y) ≠ R.zero) ⇒ " +
				"H(site_group(R, «first»(V, m, α, β, Q, l), p)) ≤ c",
			"(∃y:(num → num → num). «second»(V, m, α, β, Q, l).coeff(y) ≠ R.zero) ⇒ " +
				"H(site_group(R, «second»(V, m, α, β, Q, l), p)) ≤ c",
		},
		Conclusion: "H(site_group(R, V, p)) + " +
			"price_distance(R, H, p(α), p(β)) * log(&(binomial(Q, l))) / log(&2) ≤ " +
			"c + price_diversity(R, H, S)",
		Abbrev: Abbrev{
			// The two terms of the split, and the wired tensor they add to, placed by p.
			{Name: "placedFirst", Text: "site_group(R, «first»(V, m, α, β, Q, l), p)"},
			{Name: "placedSecond", Text: "site_group(R, «second»(V, m, α, β, Q, l), p)"},
			{Name: "placedWired", Text: "site_group(R, «wired»(V, α, β, «level»(Q, l)), p)"},
		},
	},
		func(
			a *Argument,
			R integral_domain.IntegralDomainFact[on.R],
			M *Expr[Set[B]],
			H *Arrow[site_tensor.SiteTensor[A, B], Real],
			S *Expr[Set[B]],
			I *Expr[Set[Nat]],
			V *Expr[site_tensor.SiteTensor[A, Nat]],
			p *Arrow[Nat, B],
			m, α, β, Q, l *Expr[Nat],
			c *Expr[Real],
			prices, finiteS, inside, twoSites, onI, nonzero, mInI, αOut, βOut, mLabels, degree, sites, firstBound, secondBound Fact,
		) {
			ring := integral_domain.Ring.Read(R)
			ringOps := a.TermAs[module_record.RingOps[A]]("R")
			indices := a.TermAs[Set[Nat]]("I ∪ {α, β}")
			level := a.TermAs[Set[Fun[Nat, Nat]]]("«level»(Q, l)")
			wired := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«wired»(V, α, β, «level»(Q, l))")
			first := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«first»(V, m, α, β, Q, l)")
			second := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«second»(V, m, α, β, Q, l)")
			placedFirst := a.TermAs[site_tensor.SiteTensor[A, B]]("«placedFirst»")
			placedSecond := a.TermAs[site_tensor.SiteTensor[A, B]]("«placedSecond»")
			placedSites := a.TermAs[Set[B]]("image(p, I ∪ {α, β})")

			ends := a.Have(
				"the indices of V and the wire's ends sit at sites of M, which has two distinct sites",
				"image(p, I) ⊆ M ∧ p(α) ∈ M ∧ p(β) ∈ M ∧ (∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f)",
				BySets(sites, inside, twoSites))
			levelCard := a.Conjuncts(
				At(placed_networks.ExteriorLevelCard, Q, l),
				"the labels of degree l are finitely many",
				"binomial(Q, l) in number")
			positive := a.Have(
				"binomial(Q, l) is not zero, as l ≤ Q",
				"binomial(Q, l) ≠ 0",
				ByArith(degree, binomial.EqZero.At(Q, l)))
			nonempty := a.Have(
				"so there is a label of degree l",
				"«level»(Q, l) ≠ ∅",
				By(levelCard[0], levelCard[1], positive, cardinality.CardEqZero.At(level)))
			wiredPrice := a.Have(
				"the wire adds its length times log₂ of its dimension binomial(Q, l)",
				"H(«placedWired») = "+
					"H(site_group(R, V, p)) + price_distance(R, H, p(α), p(β)) * log(&(binomial(Q, l))) / log(&2)",
				By(
					prices,
					ends,
					onI,
					nonzero,
					αOut,
					βOut,
					levelCard[0],
					nonempty,
					levelCard[1],
					Read(placed_networks.WiredPrice, R).At(M, H, I, V, α, β, level, p)))

			terms := a.Conjuncts(
				GroupPremises(
					onI, mInI, αOut, βOut, Read(placed_networks.ExteriorSplitTermsOn, ring).At(I, V, m, α, β, Q, l)),
				"the first term is a tensor on I and the wire's ends",
				"so is the second")
			sameLabels := a.Have(
				"both terms carry the wired labels",
				"«first»(V, m, α, β, Q, l).labels = «second»(V, m, α, β, Q, l).labels",
				Simp(Fwd(site_tensor.SiteLabelsDef)),
				Refl())
			placedSum := a.Have(
				"the wired tensor is the sum of the two terms, so placed it is the sum of the placed terms",
				"«placedWired» = site_sum(R, «placedFirst», «placedSecond»)",
				By(
					onI,
					mInI,
					αOut,
					βOut,
					mLabels,
					set_order.SubsetRefl.At(a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(Q)")),
					sameLabels,
					Read(placed_networks.ExteriorSplitSum, ring).At(I, V, m, α, β, Q, l),
					Read(index_placement.GroupSum, ring).At(first, second, p)))
			placedLabels := a.Have(
				"the placed terms carry the placed wired labels",
				"«placedFirst».labels = «placedSecond».labels",
				Simp(Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
				Refl())
			placedOn := a.Have(
				"placed by p at sites of the finite S, both terms are tensors on S",
				"site_tensor_on(R, S, «placedFirst») ∧ site_tensor_on(R, S, «placedSecond»)",
				By(
					terms[0],
					terms[1],
					finiteS,
					sites,
					Read(index_placement.GroupOn, ring).At(indices, first, p),
					Read(index_placement.GroupOn, ring).At(indices, second, p),
					At(site_tensor.OnMono, ringOps, placedSites, S, placedFirst),
					At(site_tensor.OnMono, ringOps, placedSites, S, placedSecond)))

			wiredOn := a.Have(
				"the wired tensor is a tensor on I and the ends",
				"site_tensor_on(R, I ∪ {α, β}, «wired»(V, α, β, «level»(Q, l)))",
				By(onI, αOut, βOut, levelCard[0], Read(placed_networks.WiredOn, ring).At(I, V, α, β, level)))
			y, atY := a.UnpackAs[Fun2[Nat, Nat, Nat]](
				GroupPremises(
					onI, αOut, βOut, nonempty, nonzero, At(placed_networks.WiredNonzero, ringOps, I, V, α, β, level)),
				"y")
			placedNonzero := a.Have(
				"the wired tensor is a nonzero tensor on I and the ends, so placed it has a nonzero coefficient",
				"∃u:(B → num → num). «placedWired».coeff(u) ≠ R.zero",
				By(
					site_tensor.OnOutside.Read(wiredOn),
					site_tensor.OnOffChoiceZero.Read(wiredOn),
					atY,
					At(index_placement.GroupNonzero, ringOps, indices, wired, p, y)))
			u, atU := a.UnpackAs[Fun2[B, Nat, Nat]](placedNonzero, "u")
			sumAtU := a.Simplified(
				atU,
				Fwd(placedSum),
				Fwd(site_tensor.SiteSumDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(function_module.FunAddDef))
			sumNonzero := a.Have(
				"so the placed terms add to a nonzero coefficient at u",
				"∃v:(B → num → num). «placedFirst».coeff(v) + «placedSecond».coeff(v) ≠ R.zero",
				Derive(func(b *Argument) {
					b.Take(u)
					b.Show(
						"the placed wired coefficient at u is the sum of the placed terms' coefficients there",
						By(sumAtU))
				}))
			firstKept := a.Have(
				"the placed first term vanishes everywhere or costs at most c",
				"(∀v:(B → num → num). «placedFirst».coeff(v) = R.zero) ∨ H(«placedFirst») ≤ c",
				Derive(func(b *Argument) {
					b.Cases(b.Term("∀v:(B → num → num). «placedFirst».coeff(v) = R.zero"))
					b.When(
						"the placed first term vanishes everywhere",
						func(d *Argument, vanishes Fact) {
							d.Show(
								"so the first alternative holds",
								By(vanishes))
						})
					b.Otherwise(
						"the placed first term is nonzero somewhere, so the first term is nonzero and costs at most c",
						func(d *Argument, somewhere Fact) {
							v, atV := d.UnpackAs[Fun2[B, Nat, Nat]](
								d.Have(
									"some coefficient of the placed first term is not zero",
									"∃v:(B → num → num). «placedFirst».coeff(v) ≠ R.zero",
									By(somewhere)),
								"v")
							nonzeroFirst := d.Have(
								"a placed coefficient that is not zero is the first term's at the choice v unpacks to",
								"∃y:(num → num → num). «first»(V, m, α, β, Q, l).coeff(y) ≠ R.zero",
								Derive(func(e *Argument) {
									e.Take(e.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λj:num. v(p(i), num_pair(i, j))"))
									e.Show(
										"where the placed first term is nonzero, so is the first term at the choice v unpacks to",
										By(atV, index_placement.GroupNonzeroConverse.At(ringOps, first, p, v)))
								}))
							d.Show(
								"by the bound on it",
								By(nonzeroFirst, firstBound))
						})
				}))
			secondKept := a.Have(
				"the placed second term vanishes everywhere or costs at most c",
				"(∀v:(B → num → num). «placedSecond».coeff(v) = R.zero) ∨ H(«placedSecond») ≤ c",
				Derive(func(b *Argument) {
					b.Cases(b.Term("∀v:(B → num → num). «placedSecond».coeff(v) = R.zero"))
					b.When(
						"the placed second term vanishes everywhere",
						func(d *Argument, vanishes Fact) {
							d.Show(
								"so the first alternative holds",
								By(vanishes))
						})
					b.Otherwise(
						"the placed second term is nonzero somewhere, so the second term is nonzero and costs at most c",
						func(d *Argument, somewhere Fact) {
							v, atV := d.UnpackAs[Fun2[B, Nat, Nat]](
								d.Have(
									"some coefficient of the placed second term is not zero",
									"∃v:(B → num → num). «placedSecond».coeff(v) ≠ R.zero",
									By(somewhere)),
								"v")
							nonzeroSecond := d.Have(
								"a placed coefficient that is not zero is the second term's at the choice v unpacks to",
								"∃y:(num → num → num). «second»(V, m, α, β, Q, l).coeff(y) ≠ R.zero",
								Derive(func(e *Argument) {
									e.Take(e.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λj:num. v(p(i), num_pair(i, j))"))
									e.Show(
										"where the placed second term is nonzero, so is the second term at the choice v unpacks to",
										By(atV, index_placement.GroupNonzeroConverse.At(ringOps, second, p, v)))
								}))
							d.Show(
								"by the bound on it",
								By(nonzeroSecond, secondBound))
						})
				}))
			placedWiredPrice := a.Have(
				"the placed wired tensor is the sum of the placed terms, which costs at most c plus a bit",
				"H(«placedWired») ≤ c + price_diversity(R, H, S)",
				By(
					placedSum,
					prices,
					finiteS,
					inside,
					twoSites,
					placedOn,
					placedLabels,
					sumNonzero,
					firstKept,
					secondKept,
					Read(spectral_prices.PriceSum, ring).At(M, H, S, placedFirst, placedSecond, c)))
			a.Show(
				"V placed by p with the wire costs the placed wired tensor",
				ByArith(wiredPrice, placedWiredPrice))
		}),
})}

// splitPrice — one exterior split: V with m at c plus the wire a–b of degree l costs at most the larger of the two terms' bounds plus the price of a bit shared by S.
// Place the indices as p does with m moved to c: V's indices and the wire's
// ends still sit at sites of S, the ends at a and b, as α and β are no index
// of V. Where the first term of the split is nonzero it costs at most its own
// bound (ExteriorFirstPrice), and where the second is, at most its own (ExteriorSecondPrice),
// so each costs at most the larger of the two; one split of m with that bound
// for both terms (ExteriorSplitBound) is the claim.
var splitPrice = splitPriceThm{family.Add(registry.ProofEntry{
	Name: "splitPrice",
	Key:  "prop_49c9128e08589304",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m α β Q l:num. " +
			"∀a b c:B.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"finite(S)",
			"S ⊆ M",
			"∃e f:B. e ∈ S ∧ f ∈ S ∧ e ≠ f",
			"site_tensor_on(R, I, V)",
			"∃y:(num → num → num). V.coeff(y) ≠ R.zero",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"α ≠ β",
			"V.labels(m) = number_labels(Q)",
			"l ≤ Q",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ S",
			"p(α) = a",
			"p(β) = b",
			"a ∈ S",
			"b ∈ S",
			"c ∈ S",
		},
		Conclusion: "H(site_group(R, V, λi:num. COND(i = m, c, p(i)))) + " +
			"price_distance(R, H, a, b) * log(&(binomial(Q, l))) / log(&2) ≤ " +
			"max(H(site_group(R, V, λi:num. COND(i = m, b, p(i)))) + " +
			"    price_distance(R, H, a, c) * log(&(binomial(Q, l))) / log(&2) + " +
			"    price_distance(R, H, c, b) * log(&(binomial(Q, l + 1))) / log(&2), " +
			"    H(site_group(R, V, λi:num. COND(i = m, a, p(i)))) + " +
			"    price_distance(R, H, a, c) * log(&(binomial(Q, l - 1))) / log(&2) + " +
			"    price_distance(R, H, c, b) * log(&(binomial(Q, l))) / log(&2)) + " +
			"price_diversity(R, H, S)",
	},
		func(
			arg *Argument,
			R integral_domain.IntegralDomainFact[on.R],
			M *Expr[Set[B]],
			H *Arrow[site_tensor.SiteTensor[A, B], Real],
			S *Expr[Set[B]],
			I *Expr[Set[Nat]],
			V *Expr[site_tensor.SiteTensor[A, Nat]],
			p *Arrow[Nat, B],
			m, α, β, Q, l *Expr[Nat],
			a, b, c *Expr[B],
			prices, finiteS, inside, twoSites, onI, nonzero, mInI, αOut, βOut, ends, mLabels, degree, sites, atα, atβ, aIn, bIn, cIn Fact,
		) {
			inM := arg.Have(
				"S lies in M, so M has two distinct sites and holds "+
					"the sites of V's indices other than m, and a, b and c",
				"(∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f) ∧ (∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ M) ∧ a ∈ M ∧ b ∈ M ∧ c ∈ M",
				BySets(inside, twoSites, sites, aIn, bIn, cIn))
			apart := arg.Have(
				"α and β lie outside I, where m lies, so neither end of the wire is m",
				"α ≠ m ∧ β ≠ m",
				By(mInI, αOut, βOut))
			moved := arg.TermAs[Fun[Nat, B]]("λi:num. COND(i = m, c, p(i))")
			placed := arg.Have(
				"with m moved to c, V's indices and the wire's ends, at a and b, still sit at sites of S",
				"image(λi:num. COND(i = m, c, p(i)), I ∪ {α, β}) ⊆ S",
				BySets(sites, apart, atα, atβ, aIn, bIn, cIn))
			bound, boundDef := arg.LetAs[Real](
				"bound",
				"max(H(site_group(R, V, λi:num. COND(i = m, b, p(i)))) + "+
					"    price_distance(R, H, a, c) * log(&(binomial(Q, l))) / log(&2) + "+
					"    price_distance(R, H, c, b) * log(&(binomial(Q, l + 1))) / log(&2), "+
					"    H(site_group(R, V, λi:num. COND(i = m, a, p(i)))) + "+
					"    price_distance(R, H, a, c) * log(&(binomial(Q, l - 1))) / log(&2) + "+
					"    price_distance(R, H, c, b) * log(&(binomial(Q, l))) / log(&2))")
			firstBound := arg.Have(
				"where the first term is nonzero, placed with m at c it costs at most the larger bound",
				Statement{
					Hypotheses: []string{"∃y:(num → num → num). «first»(V, m, α, β, Q, l).coeff(y) ≠ R.zero"},
					Conclusion: "H(site_group(R, «first»(V, m, α, β, Q, l), λi:num. COND(i = m, c, p(i)))) ≤ bound",
				},
				Derive(func(d *Argument) {
					nonzeroFirst := d.Assume()
					d.Show(
						"its own bound, V with m at b and the wires a–c and "+
							"c–b of degrees l and l + 1, is the first of the two",
						ByArith(
							prices,
							inM,
							onI,
							mInI,
							αOut,
							βOut,
							ends,
							mLabels,
							atα,
							atβ,
							nonzeroFirst,
							boundDef,
							Read(ExteriorFirstPrice, R).At(M, H, I, V, p, m, α, β, Q, l, a, b, c)))
				}))
			secondBound := arg.Have(
				"where the second term is nonzero, placed with m at c it costs at most the larger bound",
				Statement{
					Hypotheses: []string{"∃y:(num → num → num). «second»(V, m, α, β, Q, l).coeff(y) ≠ R.zero"},
					Conclusion: "H(site_group(R, «second»(V, m, α, β, Q, l), λi:num. COND(i = m, c, p(i)))) ≤ bound",
				},
				Derive(func(d *Argument) {
					nonzeroSecond := d.Assume()
					d.Show(
						"its own bound, V with m at a and the wires a–c and "+
							"c–b of degrees l − 1 and l, is the second of the two",
						ByArith(
							prices,
							inM,
							onI,
							mInI,
							αOut,
							βOut,
							ends,
							mLabels,
							atα,
							atβ,
							nonzeroSecond,
							boundDef,
							Read(ExteriorSecondPrice, R).At(M, H, I, V, p, m, α, β, Q, l, a, b, c)))
				}))
			arg.Show(
				"one split of m, both terms bounded by the larger bound, the wire's ends sitting at a and b",
				By(
					prices,
					finiteS,
					inside,
					twoSites,
					onI,
					nonzero,
					mInI,
					αOut,
					βOut,
					mLabels,
					degree,
					placed,
					firstBound,
					secondBound,
					apart,
					atα,
					atβ,
					Read(ExteriorSplitBound, R).At(M, H, S, I, V, moved, m, α, β, Q, l, bound)))
		}),
})}
