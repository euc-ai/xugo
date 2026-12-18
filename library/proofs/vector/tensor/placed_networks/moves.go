// moves.go — moving one index of a placed tensor: what it costs.

package placed_networks

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// MoveAlongWire — moving the index m of a placed tensor to the site of a fresh
// index α is a restriction of the tensor with a wire adjoined between α and a
// second fresh index β that sits with m, the wire carrying the labels of m. The
// restriction is a network of gates, one at each index of I and one at α, each
// sitting at the site q gives its index: the gate at α compares the label the
// moved tensor places there, at m, with the wire's end α; the gate at m
// compares the labels of m and β, which sit together; every other gate compares
// a label of T with itself. At a choice t of T's labels every gate passes at the
// choice that copies t's label at m to the wire's two ends, where the wired
// coefficient is T's at t; at any other choice of the wired labels a gate fails
// or the wire's ends disagree, and the term is zero. So T's coefficient at t is
// the sum NetworkRestriction asks for, and the gates make the restriction.
var MoveAlongWire = moveAlongWireThm{family.Add(registry.ProofEntry{
	Name: "MoveAlongWire",
	Key:  "prop_91f38a0d9c75a853",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(num). ∀T:site_tensor(A, num). ∀q:(num → B). ∀m α β:num.",
		Hypotheses: []string{
			"site_tensor_on(R, I, T)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"q(β) = q(m)",
		},
		Conclusion: "site_restriction(R, " +
			"    image(q, I ∪ {α, β}), " +
			"    site_group(R, T, «moved»), " +
			"    site_group(R, «wired»(T, α, β, T.labels(m)), q))",
		Abbrev: Abbrev{
			// T's indices placed by q, with m moved to the site of α.
			{Name: "moved", Text: "λi:num. COND(i = m, q(α), q(i))"},
			// The gate at the index g: at α the moved label against the wire's end
			// α, at m the label of m against the wire's end β, elsewhere a label of
			// T against itself; and the product of the gates.
			{Name: "gate", Text: "λg:num. λt:(num → num → num). λu:(num → num → num). " +
				"    COND(g = α, " +
				"        COND(u(α) = t(m), R.one, R.zero), " +
				"        COND(g = m, COND(u(m) = u(β), R.one, R.zero), COND(u(g) = t(g), R.one, R.zero)))"},
			{Name: "weight", Text: "λt:(num → num → num). λu:(num → num → num). " +
				"    module_sum(R.mul, R.one, I ∪ {α}, λg:num. «gate»(g, t, u))"},
			// t with its label at m copied to the wire's two ends.
			{Name: "spread", Text: "λt:(num → num → num). λi:num. COND(i = α ∨ i = β, t(m), t(i))"},
			// The choices of T's labels, and of the wired labels.
			{Name: "choicesOfT", Text: "indexed_functions(I, λi:num. λk:num. 0, T.labels)"},
			{Name: "wiredChoices", Text: "indexed_functions(I ∪ {α, β}, " +
				"    λi:num. λk:num. 0, " +
				"    «wired»(T, α, β, T.labels(m)).labels)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		T *Expr[site_tensor.SiteTensor[A, Nat]],
		q *Arrow[Nat, B],
		m, α, β *Expr[Nat],
		onI, mInI, αOut, βOut, βWithM Fact,
	) {
		products := comm_ring.MulMonoidOn.Read(R)
		gates := a.TermAs[Set[Nat]]("I ∪ {α}")
		sites := a.TermAs[Set[Nat]]("I ∪ {α, β}")
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(m)")
		wiredChoices := a.TermAs[Set[Fun2[Nat, Nat, Nat]]]("«wiredChoices»")
		noLabel := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0")
		wiredLabels := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«wired»(T, α, β, T.labels(m)).labels")

		finiteI, finiteLabels := site_tensor.OnFinite.Read(onI), site_tensor.OnLabelsFinite.Read(onI)
		choicesIn := site_tensor.OnChoiceCoeff.Read(onI)
		wiredOn := a.Have(
			"T with the wire adjoined is a tensor on I and the wire's ends",
			"site_tensor_on(R, I ∪ {α, β}, «wired»(T, α, β, T.labels(m)))",
			By(onI, αOut, βOut, finiteLabels.At(m), Read(WiredOn, R).At(I, T, α, β, labels)))
		wiredLabelsFinite := site_tensor.OnLabelsFinite.Read(wiredOn)
		wiredCoefficients := a.Have(
			"every wired coefficient lies in the ring",
			"∀u:(num → num → num). «wired»(T, α, β, T.labels(m)).coeff(u) ∈ R.carrier",
			By(wiredOn, site_tensor.OnCoeffIn.Read(R)))
		finitely := a.Have(
			"the indices with the wire's ends, the gates and the sites are finitely many",
			"finite(I ∪ {α, β}) ∧ finite(I ∪ {α}) ∧ finite(image(q, I ∪ {α, β}))",
			By(
				finiteI,
				finite_set.FiniteUnion.At(I, a.TermAs[Set[Nat]]("{α, β}")),
				finite_set.FiniteUnion.At(I, a.TermAs[Set[Nat]]("{α}")),
				finite_set.FiniteInsert.At(α, a.TermAs[Set[Nat]]("{β}")),
				finite_set.FiniteSing.At(β),
				finite_set.FiniteSing.At(α),
				finite_set.FiniteImage.At(q, sites)))
		placed := a.Have(
			"the moved T and the gates are placed at sites of the wired tensor",
			"image(«moved», I) ⊆ image(q, I ∪ {α, β}) ∧ image(q, I ∪ {α}) ⊆ image(q, I ∪ {α, β})",
			BySets())
		gatesIn := a.Have(
			"every gate, one or zero, lies in the ring",
			"∀g:num. ∀t u:(num → num → num). «gate»(g, t, u) ∈ R.carrier",
			By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
		local := a.Have(
			"each gate reads only the labels the two tensors place at its site",
			"∀g:num. ∀t u:(num → num → num). "+
				"    «gate»(g, t, u) = «gate»(g, «at»(«moved», t, q(g)), «at»(q, u, q(g)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				b.FixAs[Fun2[Nat, Nat, Nat]]()
				b.FixAs[Fun2[Nat, Nat, Nat]]()
				b.Cases(b.Term("g = α"))
				b.When(
					"the gate at α sits at q(α), where the moved T places m and the wired tensor α",
					func(c *Argument, atα Fact) {
						c.Show(
							"it reads t at m and u at α",
							By(Normalized, atα))
					})
				b.Otherwise(
					"any other gate sits at the site of its own index",
					func(c *Argument, notα Fact) {
						c.Cases(c.Term("g = m"))
						c.When(
							"the gate at m sits at q(m), where the wired tensor places m and β",
							func(d *Argument, atM Fact) {
								d.Show(
									"it reads u at m and at β",
									By(Normalized, notα, βWithM, atM))
							})
						c.Otherwise(
							"a gate at another index g reads t and u at g, placed at q(g) by both",
							func(d *Argument, notM Fact) {
								d.Show(
									"it reads t and u at g",
									By(Normalized, notα, notM))
							})
					})
			}))
		termsIn := a.Have(
			"each term of a sum over the wired choices, a product "+
				"of gates times a wired coefficient, lies in the ring",
			"∀t u:(num → num → num). «weight»(t, u) * «wired»(T, α, β, T.labels(m)).coeff(u) ∈ R.carrier",
			By(
				finitely,
				gatesIn,
				wiredCoefficients,
				comm_ring.MulIn.Read(R),
				finite_sum.ModuleSumIn.Read(products)))
		spreadIn := a.Have(
			"copying t's label at m to the wire's ends gives a choice of the wired labels",
			"∀t:(num → num → num). t ∈ «choicesOfT» ⇒ «spread»(t) ∈ «wiredChoices»",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]()
				chosen := b.Unfolded(b.Assume(), indexed_functions.IndexedFunctionsDef)
				b.Show(
					"at the wire's ends it carries t's label at m, a label of m, and elsewhere t's",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(chosen, mInI, αOut, βOut))
			}))
		offSpread := a.Have(
			"at any other wired choice some gate fails, or the wire's ends disagree, and the term is zero",
			Statement{
				Binders: "∀t u:(num → num → num).",
				Hypotheses: []string{
					"t ∈ «choicesOfT»",
					"u ∈ «wiredChoices»",
					"u ≠ «spread»(t)",
				},
				Conclusion: "«weight»(t, u) * «wired»(T, α, β, T.labels(m)).coeff(u) = R.zero",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Fun2[Nat, Nat, Nat]]()
				u := b.FixAs[Fun2[Nat, Nat, Nat]]()
				given := b.Conjuncts(
					b.Assume(),
					"t is a choice of T's labels",
					"u is a choice of the wired labels",
					"u is not the spread of t")
				b.Cases(b.Term("u(α) ∈ T.labels(m) ∧ u(α) = u(β)"))
				b.When(
					"where the wire's ends agree on a label of m, some gate fails",
					func(c *Argument, ends Fact) {
						passing := c.Have(
							"a choice whose ends agree and which every gate passes is the spread of t",
							"u(α) = t(m) ∧ u(m) = u(β) ∧ (∀i:num. i ∈ I ∧ i ≠ m ⇒ u(i) = t(i)) ⇒ u = «spread»(t)",
							Derive(func(d *Argument) {
								passes := d.Assume()
								pointwise := d.Have(
									"on I and the wire's ends u reads t's labels, t's label at m at the ends and at m",
									"∀i:num. i ∈ I ∪ {α, β} ⇒ u(i) = «spread»(t, i)",
									BySets(passes, ends, αOut, βOut))
								d.Show(
									"two wired choices that agree on I and the ends are one",
									By(
										given[1],
										pointwise,
										spreadIn.At(t),
										given[0],
										indexed_functions.IndexedFunctionsExtensional.At(
											sites,
											noLabel,
											wiredLabels,
											u,
											d.TermAs[Fun2[Nat, Nat, Nat]]("«spread»(t)"))))
							}))
						g, failing := c.ObtainAs[Nat](
							"u is not the spread of t, so the gate at α, at m or at an index of I fails",
							"∃g:num. g ∈ I ∪ {α} ∧ «gate»(g, t, u) = R.zero",
							BySets(given[2], passing, mInI, αOut))
						zero := c.Have(
							"a failing gate makes the product of the gates zero",
							"«weight»(t, u) = R.zero",
							By(
								failing,
								finitely,
								gatesIn,
								comm_ring.MulLeftZeroOn.Read(R),
								Read(finite_sum.ModuleSumAbsorbing, products).At(
									gates,
									g,
									c.TermAs[A]("R.zero"),
									c.TermAs[Fun[Nat, A]]("λh:num. «gate»(h, t, u)"))))
						c.Show(
							"and zero times the wired coefficient is zero",
							By(zero, wiredCoefficients.At(u), comm_ring.MulLeftZeroOn.Read(R)))
					})
				b.Otherwise(
					"elsewhere the wired coefficient is zero",
					func(c *Argument, apart Fact) {
						c.Show(
							"and the product of the gates times zero is zero",
							By(
								apart,
								finitely,
								gatesIn,
								comm_ring.MulRightZeroOn.Read(R),
								finite_sum.ModuleSumIn.Read(products).At(
									gates,
									c.TermAs[Fun[Nat, A]]("λh:num. «gate»(h, t, u)"))))
					})
			}))
		formula := a.Have(
			"T's coefficient at a choice t sums, over the wired choices "+
				"u, the product of the gates times the wired coefficient",
			Statement{
				Binders:    "∀t:(num → num → num).",
				Hypotheses: []string{"t ∈ «choicesOfT»"},
				Conclusion: "T.coeff(t) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    «wiredChoices», " +
					"    λu:(num → num → num). «weight»(t, u) * «wired»(T, α, β, T.labels(m)).coeff(u))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Fun2[Nat, Nat, Nat]]()
				chosen := b.Assume()
				spread := b.TermAs[Fun2[Nat, Nat, Nat]]("«spread»(t)")
				ends := b.Have(
					"t carries a label of m at m and the one label λk. 0 at the wire's ends, outside I",
					"t(m) ∈ T.labels(m) ∧ t(α) = (λk:num. 0) ∧ t(β) = (λk:num. 0)",
					BySets(
						chosen,
						mInI,
						αOut,
						βOut,
						indexed_functions.IndexedFunctionsDef.At(
							I,
							noLabel,
							b.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("T.labels"))))
				passes := b.Have(
					"at the spread of t every gate compares equal labels and is one",
					"∀g:num. g ∈ I ∪ {α} ⇒ «gate»(g, t, «spread»(t)) = R.one",
					BySets(mInI, αOut, βOut))
				cleared := b.Have(
					"with the wire's ends cleared the spread of t is t again",
					"(λi:num. COND(i = α ∨ i = β, λk:num. 0, «spread»(t, i))) = t",
					Funext(),
					By(ends))
				b.Show(
					"only the spread of t adds to the sum, where the "+
						"gates are one and the wired coefficient is T's at t",
					CalcEq(
						Leg(
							b.TermAs[A]("R.one * T.coeff(t)"),
							"one times T's coefficient at t",
							By(chosen, choicesIn, comm_monoid.LeftIdentityOn.Read(products))),
						Leg(
							b.TermAs[A]("«weight»(t, «spread»(t)) * «wired»(T, α, β, T.labels(m)).coeff(«spread»(t))"),
							"the gates at the spread of t are one, and its wired coefficient is T's at t",
							By(
								passes,
								finitely,
								cleared,
								ends,
								finite_sum.ModuleSumIdentity.Read(products).At(
									gates,
									b.TermAs[Fun[Nat, A]]("λg:num. «gate»(g, t, «spread»(t))")))),
						FinalLeg(
							"every other wired choice adds nothing",
							By(
								finitely,
								wiredLabelsFinite,
								termsIn.At(t),
								spreadIn.At(t),
								chosen,
								offSpread.At(t),
								indexed_functions.IndexedFunctionsFinite.At(sites, noLabel, wiredLabels),
								finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)).At(
									wiredChoices,
									spread,
									b.TermAs[Fun[Fun2[Nat, Nat, Nat], A]](
										"λu:(num → num → num). «weight»(t, u) * «wired»(T, α, β, T.labels(m)).coeff(u)"))))))
			}))
		a.Show(
			"the gates at the indices of I and at α, each at its site, take the wired tensor to the moved T",
			By(
				onI,
				wiredOn,
				finitely,
				placed,
				gatesIn,
				local,
				formula,
				set_order.SubsetRefl.At(a.TermAs[Set[B]]("image(q, I ∪ {α, β})")),
				Read(index_placement.NetworkRestriction, R).At(
					I,
					sites,
					gates,
					a.TermAs[Set[B]]("image(q, I ∪ {α, β})"),
					T,
					a.TermAs[site_tensor.SiteTensor[A, Nat]]("«wired»(T, α, β, T.labels(m))"),
					a.TermAs[Fun[Nat, B]]("«moved»"),
					q,
					q,
					a.TermAs[Fun3[Nat, Fun2[Nat, Nat, Nat], Fun2[Nat, Nat, Nat], A]]("«gate»"))))
	}),
})}

// PlacedIndexMove — moving the index m of a placed tensor from b to a raises
// its price by at most the distance from a to b times log₂ of the dimension
// of m. Where a = b there is nothing to move and the distance is zero.
// Otherwise take two indices α and β outside I and adjoin a wire between them
// carrying the labels of m, its end α at a and its end β with m at b. T with m
// at a is a restriction of that wired tensor (MoveAlongWire), so it costs no
// more; and the wired tensor costs T with m at b plus the distance from a to b
// times log₂ of the number of labels (WiredPrice).
var PlacedIndexMove = placedIndexMoveThm{family.Add(registry.ProofEntry{
	Name: "PlacedIndexMove",
	Key:  "prop_2438c6e9f3d45b1",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m:num. " +
			"∀a b:B.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
			"m ∈ I",
			"∀i:num. i ∈ I ∧ i ≠ m ⇒ p(i) ∈ M",
			"a ∈ M",
			"b ∈ M",
		},
		Conclusion: "H(site_group(R, T, λi:num. COND(i = m, a, p(i)))) ≤ " +
			"H(site_group(R, T, λi:num. COND(i = m, b, p(i)))) + " +
			"price_distance(R, H, a, b) * log(&(card(T.labels(m)))) / log(&2)",
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		T *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		m *Expr[Nat],
		a, b *Expr[B],
		prices, onI, nonzero, mInI, others, aIn, bIn Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		ringOps := arg.TermAs[module_record.RingOps[A]]("R")
		arg.Cases(arg.Term("a = b"))
		arg.When(
			"where a = b there is nothing to move, and the distance from b to itself is zero",
			func(c *Argument, same Fact) {
				c.Show(
					"so the bound adds zero to the price of T with m at b",
					same.Rw(),
					ByArith(metric_space.DistSelf.Read(spectral_prices.PriceMetric.Read(prices)).At(
						c.MemberOf[on.Any](b, bIn))))
			})
		arg.Otherwise(
			"where a ≠ b a wire from a to b carries the labels of m",
			func(c *Argument, apart Fact) {
				finiteI, finiteLabels := site_tensor.OnFinite.Read(onI), site_tensor.OnLabelsFinite.Read(onI)
				outside, offChoices := site_tensor.OnOutside.Read(onI), site_tensor.OnOffChoiceZero.Read(onI)
				α, β, fresh := c.Unpack2As[Nat, Nat](
					GroupPremises(finiteI, num_segment.FiniteMissesTwo.At(I)), "α", "β")
				labels := c.TermAs[Set[Fun[Nat, Nat]]]("T.labels(m)")
				q, qDef := c.LetAs[Fun[Nat, B]]("q", "λi:num. COND(i = α, a, COND(i = β ∨ i = m, b, p(i)))")
				wiredSites := c.TermAs[Set[B]]("image(q, I ∪ {α, β})")
				placedMoved := c.TermAs[site_tensor.SiteTensor[A, B]](
					"site_group(R, T, λi:num. COND(i = m, q(α), q(i)))")
				placedWired := c.TermAs[site_tensor.SiteTensor[A, B]](
					"site_group(R, «wired»(T, α, β, T.labels(m)), q)")
				places := c.Have(
					"q puts the wire's end α at a, its end β with m at b, and the other indices of I where p does",
					"q(α) = a ∧ q(β) = q(m) ∧ q(β) = b ∧ (∀i:num. i ∈ I ⇒ q(i) = COND(i = m, b, p(i)))",
					By(qDef, fresh, mInI))
				inM := c.Have(
					"so the wire's ends and the indices of I sit at sites of M",
					"q(α) ∈ M ∧ q(β) ∈ M ∧ image(q, I) ⊆ M ∧ image(q, I ∪ {α, β}) ⊆ M",
					BySets(places, others, aIn, bIn))
				finiteSites := c.Have(
					"the indices of T and the wire's ends land at finitely many sites",
					"finite(image(q, I ∪ {α, β}))",
					By(
						finiteI,
						finite_set.FiniteImage.At(q, c.TermAs[Set[Nat]]("I ∪ {α, β}")),
						finite_set.FiniteUnion.At(I, c.TermAs[Set[Nat]]("{α, β}")),
						finite_set.FiniteInsert.At(α, c.TermAs[Set[Nat]]("{β}")),
						finite_set.FiniteSing.At(β)))
				twoSites := c.Have(
					"a and b are two distinct sites of M",
					"∃e f:B. e ∈ M ∧ f ∈ M ∧ e ≠ f",
					By(aIn, bIn, apart))
				nonempty := c.Have(
					"T is nonzero at a choice of its labels, which carries a label at m",
					"T.labels(m) ≠ ∅",
					BySets(
						c.Unfolded(nonzero, site_tensor.SiteNonzeroDef),
						offChoices,
						mInI,
						indexed_functions.IndexedFunctionsDef.At(
							I,
							c.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. λk:num. 0"),
							c.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("T.labels"))))
				restricted := c.Have(
					"T with m moved to q(α) is a restriction of the wired T placed by q",
					"site_restriction(R, "+
						"    image(q, I ∪ {α, β}), "+
						"    site_group(R, T, λi:num. COND(i = m, q(α), q(i))), "+
						"    site_group(R, «wired»(T, α, β, T.labels(m)), q))",
					By(onI, mInI, fresh, places, Read(MoveAlongWire, ring).At(I, T, q, m, α, β)))
				movedNonzero := c.Have(
					"T is nonzero, and so is T placed with m moved",
					"site_nonzero(R, site_group(R, T, λi:num. COND(i = m, q(α), q(i))))",
					By(
						outside,
						offChoices,
						nonzero,
						site_tensor.SiteNonzeroDef,
						At(
							index_placement.GroupNonzero,
							ringOps,
							I,
							T,
							c.TermAs[Fun[Nat, B]]("λi:num. COND(i = m, q(α), q(i))"))))
				below := c.Have(
					"a restriction with a nonzero coefficient costs no more than what it restricts",
					"H(site_group(R, T, λi:num. COND(i = m, q(α), q(i)))) ≤ "+
						"H(site_group(R, «wired»(T, α, β, T.labels(m)), q))",
					By(
						prices,
						finiteSites,
						inM,
						twoSites,
						restricted,
						movedNonzero,
						Read(spectral_prices.PriceRestriction, ring).At(M, H, wiredSites, placedMoved, placedWired)))
				wirePrice := c.Have(
					"the wired T costs T placed by q plus the distance "+
						"between the wire's ends times log₂ card(T.labels(m))",
					"H(site_group(R, «wired»(T, α, β, T.labels(m)), q)) = "+
						"H(site_group(R, T, q)) + price_distance(R, H, q(α), q(β)) * log(&(card(T.labels(m)))) / log(&2)",
					By(
						prices,
						twoSites,
						onI,
						nonzero,
						fresh,
						finiteLabels.At(m),
						nonempty,
						inM,
						Read(WiredPrice, R).At(M, H, I, T, α, β, labels, q)))
				movedThere := c.Have(
					"on I, T with m moved to q(α) is placed as with m at a",
					"∀i:num. i ∈ I ⇒ COND(i = m, q(α), q(i)) = COND(i = m, a, p(i))",
					By(places))
				samePlacing := c.Have(
					"T is placed by q as with m at b, and with m moved to q(α) as with m at a",
					"site_group(R, T, λi:num. COND(i = m, q(α), q(i))) = "+
						"site_group(R, T, λi:num. COND(i = m, a, p(i))) ∧ "+
						"site_group(R, T, q) = site_group(R, T, λi:num. COND(i = m, b, p(i)))",
					By(
						outside,
						movedThere,
						places,
						At(
							index_placement.GroupCongruence,
							ringOps,
							I,
							T,
							c.TermAs[Fun[Nat, B]]("λi:num. COND(i = m, q(α), q(i))"),
							c.TermAs[Fun[Nat, B]]("λi:num. COND(i = m, a, p(i))")),
						At(
							index_placement.GroupCongruence,
							ringOps,
							I,
							T,
							q,
							c.TermAs[Fun[Nat, B]]("λi:num. COND(i = m, b, p(i))"))))
				c.Show(
					"T with m at a costs at most the wired T, which costs T with m at b plus the wire from a to b",
					By(below, wirePrice, samePlacing, places))
			})
	}),
})}
