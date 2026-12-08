// networks.go — a term of the exterior split as a network of gates on V with
// wires adjoined: placed with its new index at one end of the wire, the term is
// a restriction of V with that wire; where its entry factors through middle
// values, it is a restriction of V with two wires, one carrying the term's
// labels and one the labels of the middle values.

package placed_networks

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ExteriorTermOneWire — a term of the exterior split, placed so that its new
// index m sits with the wire's end α, is a restriction of V with the wire of
// labels L adjoined between α and β, placed alike: the entry acts at the site of
// m and α, and the wire carries its result to β. The restriction is a network
// of gates, one at each index of I and one at β, each at the site q gives its
// index: the gate at m reads the term's labels i at m and a at α and the wired
// tensor's j at m and b at α, and is the entry E(i, b, a, j); every other gate
// compares a label of the term with the wired tensor's at the same index. Where
// u agrees with t at every gate but m's, the gates multiply to the gate at m.
// At a choice t of the term's labels the choices w(j) that put the label of j at
// m and t's label at β on the wire, one for each j below Q, carry V's
// coefficient with j at m, and the gates give the entry there; at any other
// wired choice a gate fails or the wire's ends disagree. So the network sum
// over the wired choices is the term's sum over j, and the gates make the
// restriction.
var ExteriorTermOneWire = exteriorTermOneWireThm{family.Add(registry.ProofEntry{
	Name: "ExteriorTermOneWire",
	Key:  "prop_ce1bbe8f5f8159ef",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀q:(num → B). " +
			"∀m α β Q:num. " +
			"∀L:set(num → num). " +
			"∀E:(num → num → num → num → A).",
		Hypotheses: []string{
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"α ≠ β",
			"V.labels(m) = number_labels(Q)",
			"finite(L)",
			"∀i r s j:num. E(i, r, s, j) ∈ R.carrier",
			"q(α) = q(m)",
		},
		Conclusion: "site_restriction(R, " +
			"    image(q, I ∪ {α, β}), " +
			"    site_group(R, «term»(V, m, α, β, Q, L, E), q), " +
			"    site_group(R, «wired»(V, α, β, L), q))",
		Abbrev: Abbrev{
			// The gate at the index g: at m the entry E(i, b, a, j), i and a read
			// off t at m and α, j and b off u; elsewhere a label of t against u's;
			// the product of the gates, and a term of the network sum.
			{Name: "gate", Text: "λg:num. λt:(num → num → num). λu:(num → num → num). " +
				"    COND(g = m, E(t(m, 0), u(α, 0), t(α, 0), u(m, 0)), COND(u(g) = t(g), R.one, R.zero))"},
			{Name: "weight", Text: "λt:(num → num → num). λu:(num → num → num). " +
				"    module_sum(R.mul, R.one, I ∪ {β}, λg:num. «gate»(g, t, u))"},
			{Name: "summand", Text: "λt:(num → num → num). λu:(num → num → num). " +
				"    «weight»(t, u) * «wired»(V, α, β, L).coeff(u)"},
			// The wired choices.
			{Name: "choices", Text: "indexed_functions(I ∪ {α, β}, " +
				"    λi:num. λk:num. 0, " +
				"    «wired»(V, α, β, L).labels)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		q *Arrow[Nat, B],
		m, α, β, Q *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		E *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, A]]],
		onI, mInI, αOut, βOut, αβ, mLabels, finiteL, entries, αWithM Fact,
	) {
		products := comm_ring.MulMonoidOn.Read(R)
		sums := comm_ring.AddMonoidOn.Read(R)
		sites := a.TermAs[Set[Nat]]("I ∪ {α, β}")
		gates := a.TermAs[Set[Nat]]("I ∪ {β}")
		numbers := a.TermAs[Set[Nat]]("{j:num | j < Q}")
		noLabel := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0")
		wiredLabels := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«wired»(V, α, β, L).labels")
		choices := a.TermAs[Set[Fun2[Nat, Nat, Nat]]]("«choices»")
		wiredSites := a.TermAs[Set[B]]("image(q, I ∪ {α, β})")
		zero := a.TermAs[Nat]("0")

		finiteI := site_tensor.OnFinite.Read(onI)
		wiredOn := a.Have(
			"V with the wire adjoined is a tensor on I and the wire's ends",
			"site_tensor_on(R, I ∪ {α, β}, «wired»(V, α, β, L))",
			By(onI, αOut, βOut, finiteL, Read(WiredOn, R).At(I, V, α, β, L)))
		termOn := a.Have(
			"the term is a tensor on I and the wire's ends",
			"site_tensor_on(R, I ∪ {α, β}, «term»(V, m, α, β, Q, L, E))",
			By(onI, mInI, αOut, βOut, finiteL, entries, Read(ExteriorTermOn, R).At(I, V, m, α, β, Q, L, E)))
		coefficientsIn := a.Have(
			"every wired coefficient lies in the ring",
			"∀u:(num → num → num). «wired»(V, α, β, L).coeff(u) ∈ R.carrier",
			By(wiredOn, site_tensor.OnCoeffIn.Read(R)))
		finitely := a.Have(
			"the indices with the wire's ends, the gates and the sites are finitely many",
			"finite(I ∪ {α, β}) ∧ finite(I ∪ {β}) ∧ finite(image(q, I ∪ {α, β}))",
			By(
				finiteI,
				finite_set.FiniteUnion.At(I, a.TermAs[Set[Nat]]("{α, β}")),
				finite_set.FiniteUnion.At(I, a.TermAs[Set[Nat]]("{β}")),
				finite_set.FiniteInsert.At(α, a.TermAs[Set[Nat]]("{β}")),
				finite_set.FiniteSing.At(β),
				finite_set.FiniteImage.At(q, sites)))
		placed := a.Have(
			"the gates sit at sites of the wired tensor",
			"image(q, I ∪ {β}) ⊆ image(q, I ∪ {α, β})",
			BySets())
		places := a.Have(
			"m is an index of I apart from the wire's ends, and the ends are indices of the wired tensor",
			"m ∈ I ∪ {α, β} ∧ m ∈ I ∪ {β} ∧ m ≠ α ∧ m ≠ β ∧ α ∈ I ∪ {α, β} ∧ β ∈ I ∪ {α, β}",
			BySets(mInI, αOut, βOut))
		gatesIn := a.Have(
			"every gate, an entry, one or zero, lies in the ring",
			"∀g:num. ∀t u:(num → num → num). «gate»(g, t, u) ∈ R.carrier",
			By(entries, comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
		local := a.Have(
			"each gate reads only the labels the two tensors place at its site",
			"∀g:num. ∀t u:(num → num → num). «gate»(g, t, u) = «gate»(g, «at»(q, t, q(g)), «at»(q, u, q(g)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("g")
				b.FixAs[Fun2[Nat, Nat, Nat]]("t")
				b.FixAs[Fun2[Nat, Nat, Nat]]("u")
				b.Cases(b.Term("g = m"))
				b.When(
					"the gate at m sits at q(m), where both tensors place m and α",
					func(c *Argument, atM Fact) {
						c.Show(
							"it reads t and u at m and α",
							By(Normalized, atM, αWithM))
					})
				b.Otherwise(
					"any other gate sits at the site of its own index",
					func(c *Argument, notM Fact) {
						c.Show(
							"it reads t and u at g",
							By(notM))
					})
			}))
		weights := a.Have(
			"every product of the gates lies in the ring",
			"∀t u:(num → num → num). «weight»(t, u) ∈ R.carrier",
			By(finitely, gatesIn, finite_sum.ModuleSumIn.Read(products)))
		termsIn := a.Have(
			"and so does every term of the network sum",
			"∀t u:(num → num → num). «summand»(t, u) ∈ R.carrier",
			By(weights, coefficientsIn, comm_ring.MulIn.Read(R)))
		finiteChoices := a.Have(
			"the wired tensor has finitely many choices of labels",
			"finite(«choices»)",
			By(
				finitely,
				site_tensor.OnLabelsFinite.Read(wiredOn),
				indexed_functions.IndexedFunctionsFinite.At(sites, noLabel, wiredLabels)))
		labelsBelowQ := a.Have(
			"the labels of the numbers below Q are V's labels at m",
			"∀j:num. j < Q ⇒ number_label(j) ∈ V.labels(m)",
			BySets(mLabels))
		reading := a.Have(
			"a wired choice carries one of V's labels at m, "+
				"labels of L at the wire's ends, and λk. 0 elsewhere",
			Statement{
				Binders:    "∀u:(num → num → num).",
				Hypotheses: []string{"u ∈ «choices»"},
				Conclusion: "u(m) ∈ V.labels(m) ∧ " +
					"u(α) ∈ L ∧ " +
					"u(β) ∈ L ∧ " +
					"(∀i:num. i ∉ I ∪ {α, β} ⇒ u(i) = λk:num. 0)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("u")
				choice := b.Conjuncts(
					b.Unfolded(b.Assume(), indexed_functions.IndexedFunctionsDef),
					"on I and the wire's ends u carries the wired labels",
					"and the one label λk. 0 elsewhere")
				b.Show(
					"the wired labels are V's at m, apart from the ends, and those of L at α and β",
					By(places, choice[1], choice[0].At(m), choice[0].At(α), choice[0].At(β)))
			}))
		gateAtM := a.Have(
			"where u agrees with t at every gate but m's, the product of the gates is the gate at m",
			Statement{
				Binders:    "∀t u:(num → num → num).",
				Hypotheses: []string{"∀g:num. g ∈ I ∪ {β} ∧ g ≠ m ⇒ u(g) = t(g)"},
				Conclusion: "«weight»(t, u) = E(t(m, 0), u(α, 0), t(α, 0), u(m, 0))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Fun2[Nat, Nat, Nat]]("t")
				u := b.FixAs[Fun2[Nat, Nat, Nat]]("u")
				agree := b.Assume()
				factors := b.TermAs[Fun[Nat, A]]("λg:num. «gate»(g, t, u)")
				ones := b.Have(
					"every other gate compares equal labels and is one",
					"∀g:num. g ∈ delete(I ∪ {β}, m) ⇒ «gate»(g, t, u) = R.one",
					BySets(agree))
				b.Show(
					"split the gate at m off the product, the rest a product of ones",
					CalcEq(
						Leg(
							b.TermAs[A](
								"«gate»(m, t, u) * module_sum(R.mul, R.one, delete(I ∪ {β}, m), λg:num. «gate»(g, t, u))"),
							"split the gate at m off the product",
							By(finitely, places, gatesIn, finite_sum.ModuleSumDelete.Read(products).At(gates, m, factors))),
						FinalLeg(
							"the other gates are one, and the gate at m is the entry",
							By(
								ones,
								finitely,
								finite_set.FiniteDeleteImp,
								gatesIn.At(m, t, u),
								finite_sum.ModuleSumIdentity.Read(products).At(
									b.TermAs[Set[Nat]]("delete(I ∪ {β}, m)"),
									factors),
								At(
									comm_monoid.RightIdentityOn.Read(products),
									b.TermAs[A]("E(t(m, 0), u(α, 0), t(α, 0), u(m, 0))"))))))
			}))
		formula := a.Have(
			"the term's coefficient at a choice t sums, over the wired "+
				"choices u, the product of the gates times the wired coefficient",
			Statement{
				Binders:    "∀t:(num → num → num).",
				Hypotheses: []string{"t ∈ «choices»"},
				Conclusion: "«term»(V, m, α, β, Q, L, E).coeff(t) = " +
					"module_sum(R.add, R.zero, «choices», «summand»(t))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Fun2[Nat, Nat, Nat]]("t")
				chosen := b.Assume()
				tLabels := b.Conjuncts(
					GroupPremises(chosen, reading.At(t)),
					"t carries one of V's labels at m",
					"a label of L at α",
					"and at β",
					"and λk. 0 off I and the wire's ends")
				w, wDef := b.LetAs[Fun[Nat, Fun2[Nat, Nat, Nat]]](
					"w", "λj:num. λi:num. COND(i = m, number_label(j), COND(i = α, t(β), t(i)))")
				ends := b.Have(
					"w(j) carries the label of j at m and t's label at β at both of the wire's ends",
					"∀j:num. w(j, m) = number_label(j) ∧ w(j, α) = t(β) ∧ w(j, β) = t(β)",
					wDef.Rw(),
					By(places, αβ))
				elsewhere := b.Have(
					"and t's own label at every other index",
					"∀j i:num. i ≠ m ∧ i ≠ α ⇒ w(j, i) = t(i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.FixAs[Nat]("i")
						apart := c.Assume()
						c.Show(
							"w(j, i) reads t(i), i being neither m nor α",
							wDef.Rw(),
							By(apart))
					}))
				putIn := b.Have(
					"below Q, w(j) is a wired choice",
					"∀j:num. j < Q ⇒ w(j) ∈ «choices»",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						below := c.Assume()
						onSites := c.Have(
							"on I and the wire's ends w(j) carries the wired labels",
							"∀i:num. i ∈ I ∪ {α, β} ⇒ w(j, i) ∈ «wired»(V, α, β, L).labels(i)",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								inSites := d.Assume()
								d.Cases(d.Term("i = m"))
								d.When(
									"at m the label of j, one of V's labels there",
									func(e *Argument, atM Fact) {
										e.Show(
											"the label of a number below Q",
											By(atM, places, ends.At(j), below, labelsBelowQ.At(j)))
									})
								d.Otherwise(
									"away from m",
									func(e *Argument, notM Fact) {
										e.Cases(e.Term("i = α"))
										e.When(
											"at α t's label at β, a label of L",
											func(f *Argument, atα Fact) {
												f.Show(
													"t carries a label of L at β",
													By(Normalized, atα, ends.At(j), tLabels[2]))
											})
										e.Otherwise(
											"elsewhere t's own label, a wired label since t is a wired choice",
											func(f *Argument, notα Fact) {
												f.Show(
													"t carries a wired label at each index of I and the wire's ends",
													By(
														notM,
														notα,
														elsewhere.At(j, i),
														chosen,
														inSites,
														indexed_functions.IndexedFunctionsCoordinate.At(
															sites,
															noLabel,
															wiredLabels,
															i,
															t)))
											})
									})
							}))
						offSites := c.Have(
							"off them w(j) carries t's label, λk. 0",
							"∀i:num. i ∉ I ∪ {α, β} ⇒ w(j, i) = λk:num. 0",
							By(places, tLabels[3], elsewhere.At(j)))
						c.Show(
							"so w(j) is a choice of the wired labels",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							By(onSites, offSites))
					}))
				oneToOne := b.Have(
					"w is one-to-one below Q: w(j) carries the label of j at m, which holds j at place 0",
					"injective_on({j:num | j < Q}, w)",
					Unfold(functions.InjectiveOnDef),
					Derive(func(c *Argument) {
						x := c.FixAs[Nat]("x")
						y := c.FixAs[Nat]("y")
						same := c.Assume()
						c.Show(
							"the labels at m of w(x) and w(y) agree, and hold x and y at place 0",
							By(
								same,
								ends.At(x),
								ends.At(y),
								site_tensor.NumberLabelDef.At(x, zero),
								site_tensor.NumberLabelDef.At(y, zero)))
					}))
				atPut := b.Have(
					"at w(j) every gate but m's compares equal labels, "+
						"and m's is the entry between t's labels at β and α",
					"∀j:num. «weight»(t, w(j)) = E(t(m, 0), t(β, 0), t(α, 0), j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						agree := c.Have(
							"w(j) is t at every gate but m's, none of them α",
							"∀g:num. g ∈ I ∪ {β} ∧ g ≠ m ⇒ w(j, g) = t(g)",
							BySets(ends.At(j), elsewhere.At(j), αOut, αβ))
						c.Show(
							"the product of the gates is the gate at m, which reads the label of j at m and t(β) at α",
							By(
								agree,
								gateAtM.At(t, c.TermAs[Fun2[Nat, Nat, Nat]]("w(j)")),
								ends.At(j),
								site_tensor.NumberLabelDef.At(j, zero)))
					}))
				wiredAtPut := b.Have(
					"at w(j) the wire's ends both carry t's label at "+
						"β, so the wired coefficient is V's at t with j at m",
					"∀j:num. «wired»(V, α, β, L).coeff(w(j)) = V.coeff(«relabelled»(t, j))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						cleared := c.Have(
							"with the wire's ends cleared w(j) is t with the label of j at m and its ends cleared",
							"(λi:num. COND(i = α ∨ i = β, λk:num. 0, w(j, i))) = «relabelled»(t, j)",
							Funext(),
							By(ends.At(j), elsewhere.At(j), places))
						c.Show(
							"the ends agree on a label of L, so the wired coefficient is V's at the cleared choice",
							By(ends.At(j), tLabels[2], cleared))
					}))
				offImage := b.Have(
					"at any other wired choice some gate fails, or the wire's ends disagree, and the term is zero",
					"∀u:(num → num → num). u ∈ «choices» ∧ u ∉ image(w, {j:num | j < Q}) ⇒ «summand»(t, u) = R.zero",
					Derive(func(c *Argument) {
						u := c.FixAs[Fun2[Nat, Nat, Nat]]("u")
						given := c.Conjuncts(
							c.Assume(),
							"u is a wired choice",
							"u is no w(j) for j below Q")
						c.Cases(c.Term("u(α) ∈ L ∧ u(α) = u(β)"))
						c.When(
							"where the wire's ends agree on a label of L, some gate fails",
							func(d *Argument, endsAgree Fact) {
								passing := d.Have(
									"were every gate but m's passed, u would be w(j) for the label of j it carries at m",
									"(∀g:num. g ∈ I ∪ {β} ∧ g ≠ m ⇒ u(g) = t(g)) ⇒ u ∈ image(w, {j:num | j < Q})",
									Derive(func(e *Argument) {
										passes := e.Assume()
										uLabels := e.Conjuncts(
											GroupPremises(given[0], reading.At(u)),
											"u carries one of V's labels at m",
											"a label of L at α",
											"and at β",
											"and λk. 0 off I and the wire's ends")
										j, jLabel := e.UnpackAs[Nat](e.Simplified(uLabels[0], Fwd(mLabels)), "j")
										pointwise := e.Have(
											"on I and the wire's ends u reads w(j)",
											"∀i:num. i ∈ I ∪ {α, β} ⇒ u(i) = w(j, i)",
											wDef.Rw(),
											BySets(passes, endsAgree, jLabel, mInI, αOut, βOut, αβ))
										same := e.Have(
											"two wired choices that agree on I and the wire's ends are one",
											"u = w(j)",
											By(
												given[0],
												jLabel,
												putIn.At(j),
												pointwise,
												indexed_functions.IndexedFunctionsExtensional.At(
													sites,
													noLabel,
													wiredLabels,
													u,
													e.TermAs[Fun2[Nat, Nat, Nat]]("w(j)"))))
										e.Show(
											"so u is w(j) for j below Q",
											By(same, jLabel, set_basic.InImage.At(w, numbers, u)))
									}))
								g, failing := d.ObtainAs[Nat](
									"so the gate at some index g of I ∪ {β} other than m compares two different labels",
									"∃g:num. g ∈ I ∪ {β} ∧ «gate»(g, t, u) = R.zero",
									By(given[1], passing))
								zeroWeight := d.Have(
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
											d.TermAs[A]("R.zero"),
											d.TermAs[Fun[Nat, A]]("λh:num. «gate»(h, t, u)"))))
								d.Show(
									"and zero times the wired coefficient is zero",
									By(zeroWeight, coefficientsIn.At(u), comm_ring.MulLeftZeroOn.Read(R)))
							})
						c.Otherwise(
							"elsewhere the wired coefficient is zero",
							func(d *Argument, apart Fact) {
								zeroCoefficient := d.Have(
									"the wire's ends do not agree on a label of L",
									"«wired»(V, α, β, L).coeff(u) = R.zero",
									By(apart))
								d.Show(
									"and the product of the gates times zero is zero",
									By(zeroCoefficient, weights.At(t, u), comm_ring.MulRightZeroOn.Read(R)))
							})
					}))
				summand := b.TermAs[Fun[Fun2[Nat, Nat, Nat], A]]("«summand»(t)")
				puts := b.TermAs[Set[Fun2[Nat, Nat, Nat]]]("image(w, {j:num | j < Q})")
				b.Show(
					"the network sum runs over the w(j), one for each j below Q, and is the term's sum over j",
					CalcEq(
						Leg(
							b.TermAs[A]("module_sum(R.add, "+
								"    R.zero, "+
								"    {j:num | j < Q}, "+
								"    λj:num. E(t(m, 0), t(β, 0), t(α, 0), j) * V.coeff(«relabelled»(t, j)))"),
							"at a choice of its labels the term's coefficient is its sum over V's labels j at m",
							By(tLabels[0], tLabels[1], tLabels[2])),
						Leg(
							b.TermAs[A]("module_sum(R.add, R.zero, {j:num | j < Q}, λj:num. «summand»(t, w(j)))"),
							"term by term: the gates at w(j) give the entry, "+
								"and the wired coefficient there is V's with j at m",
							By(atPut, wiredAtPut, finite_sum.ModuleSumCongruence)),
						Leg(
							b.TermAs[A]("module_sum(R.add, R.zero, image(w, {j:num | j < Q}), «summand»(t))"),
							"w is one-to-one below Q, so the sum runs over the w(j)",
							By(
								oneToOne,
								termsIn,
								num_segment.FiniteBelowStrict.At(Q),
								finite_sum.ModuleSumImage.Read(sums).At(numbers, w, summand))),
						FinalLeg(
							"the w(j) are wired choices, and every other wired choice adds nothing",
							By(
								finiteChoices,
								putIn,
								set_image.ImageSubsetIff,
								termsIn,
								offImage,
								finite_sum.ModuleSumSupport.Read(sums).At(choices, puts, summand)))))
			}))
		a.Show(
			"the gates at the indices of I and at β, each at its site, take the wired tensor to the term",
			By(
				termOn,
				wiredOn,
				finitely,
				placed,
				gatesIn,
				local,
				formula,
				set_order.SubsetRefl.At(wiredSites),
				Read(index_placement.NetworkRestriction, R).At(
					sites,
					sites,
					gates,
					wiredSites,
					a.TermAs[site_tensor.SiteTensor[A, Nat]]("«term»(V, m, α, β, Q, L, E)"),
					a.TermAs[site_tensor.SiteTensor[A, Nat]]("«wired»(V, α, β, L)"),
					q,
					q,
					q,
					a.TermAs[Fun3[Nat, Fun2[Nat, Nat, Nat], Fun2[Nat, Nat, Nat], A]]("«gate»"))))
	}),
})}

// ExteriorTermTwoWires — a term of the exterior split whose entry factors
// through middle values, Σ_{g ∈ G} P(j, r, g)·C(i, g, s) at (i, r, s, j), its
// new index m moved to the site c, is a restriction of V, its index m at the
// site of β, with two wires adjoined: one carrying the term's labels L from α
// at p(α) to a fresh index γ at c, one carrying the labels of the middle values
// D from a fresh index δ at c to β at p(β). The middle factor C vanishes at the
// values of G outside D. The restriction is a network of gates, each at the
// site the wired placing gives its index: at c the factor C, read at the
// term's label i at m, takes the label at γ to the one at δ; at p(β) the factor
// P, read at the label j V carries at m, takes the label at β to the term's;
// every other gate compares a label of the term with the wired tensor's at the
// same index. At a choice t of the term's labels the gates pass only the spread
// choices, which carry the label of a number j below Q at m, that of a middle
// value e at δ and β, t's label at α at α and γ, and t's elsewhere; there the
// gates give P(j, ·, e)·C(i, e, ·) and the wired coefficient is V's with j at
// m. Summed over j and e this is the term's coefficient, C vanishing off D.
var ExteriorTermTwoWires = exteriorTermTwoWiresThm{family.Add(registry.ProofEntry{
	Name: "ExteriorTermTwoWires",
	Key:  "prop_7d23f6849bb9ddae",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀p:(num → B). " +
			"∀m α β γ δ Q:num. " +
			"∀c:B. " +
			"∀L:set(num → num). " +
			"∀G D:set(num). " +
			"∀P C:(num → num → num → A).",
		Hypotheses: []string{
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"α ≠ β",
			"γ ∉ I ∪ {α, β}",
			"δ ∉ I ∪ {α, β}",
			"γ ≠ δ",
			"V.labels(m) = number_labels(Q)",
			"finite(L)",
			"finite(G)",
			"D ⊆ G",
			"∀x y z:num. P(x, y, z) ∈ R.carrier ∧ C(x, y, z) ∈ R.carrier",
			"∀i g:num. ∀x:(num → num). x ∈ L ∧ g ∈ G ∧ g ∉ D ⇒ C(i, g, x(0)) = R.zero",
		},
		Conclusion: "site_restriction(R, " +
			"    image(«placing», I ∪ {α, β, γ, δ}), " +
			"    site_group(R, «term»(V, m, α, β, Q, L, «factored»), «moved»), " +
			"    site_group(R, «wires», «placing»))",
		Abbrev: Abbrev{
			// The entry at (i, r, s, j), factored through the middle values g of G.
			{Name: "factored", Text: "λi:num. λr:num. λs:num. λj:num. " +
				"    module_sum(R.add, R.zero, G, λg:num. P(j, r, g) * C(i, g, s))"},
			// The labels of the middle values, and V with the wire α–γ carrying L
			// and the wire δ–β carrying them.
			{Name: "middle", Text: "{number_label(e) | e:num | e ∈ D}"},
			{Name: "wires", Text: "«wired»(«wired»(V, α, γ, L), δ, β, «middle»)"},
			// The indices placed by p, m moved to c; and the wired placing: γ and δ
			// at c, m with β at p(β).
			{Name: "moved", Text: "λi:num. COND(i = m, c, p(i))"},
			{Name: "placing", Text: "λi:num. COND(i = γ ∨ i = δ, c, COND(i = m, p(β), p(i)))"},
			// The gate at the index g: the middle factor C at γ, the factor P at m,
			// and elsewhere a label of t against the same index's label of u; and
			// the product of the gates.
			{Name: "gate", Text: "λg:num. λt:(num → num → num). λu:(num → num → num). " +
				"    COND(g = γ, " +
				"        C(t(m, 0), u(δ, 0), u(γ, 0)), " +
				"        COND(g = m, P(u(m, 0), t(β, 0), u(β, 0)), COND(u(g) = t(g), R.one, R.zero)))"},
			{Name: "weight", Text: "λt:(num → num → num). λu:(num → num → num). " +
				"    module_sum(R.mul, R.one, I ∪ {α, γ}, λg:num. «gate»(g, t, u))"},
			// The choices of the wired labels.
			{Name: "wiredChoices", Text: "indexed_functions(I ∪ {α, β, γ, δ}, " +
				"    λi:num. λk:num. 0, " +
				"    «wires».labels)"},
			// The pairs of a number below Q and a middle value.
			{Name: "pairs", Text: "set_cross({j:num | j < Q}, D)"},
			// The spread choice of j and e at t: the label of e on the wire δ–β, t's
			// label at α on the wire α–γ, the label of j at m, t's elsewhere;
			// and the spread choices of the pairs.
			{Name: "spread", Text: "λt:(num → num → num). λj:num. λe:num. λi:num. " +
				"    COND(i = δ ∨ i = β, " +
				"        number_label(e), " +
				"        COND(i = α ∨ i = γ, t(α), COND(i = m, number_label(j), t(i))))"},
			{Name: "spreads", Text: "λt:(num → num → num). " +
				"    image(λq:prod(num, num). «spread»(t, fst(q), snd(q)), «pairs»)"},
			// The gates other than those at γ and m.
			{Name: "otherGates", Text: "delete(delete(I ∪ {α, γ}, γ), m)"},
			// The entry between t's labels at β and α through the middle value g.
			{Name: "entry", Text: "λt:(num → num → num). λj:num. λg:num. " +
				"    P(j, t(β, 0), g) * C(t(m, 0), g, t(α, 0))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		p *Arrow[Nat, B],
		m, α, β, γ, δ, Q *Expr[Nat],
		c *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		G, D *Expr[Set[Nat]],
		P, C *Expr[Fun3[Nat, Nat, Nat, A]],
		onI, mInI, αOut, βOut, αβ, γOut, δOut, γδ, mLabels, finiteL, finiteG, middle, factorsIn, vanishing Fact,
	) {
		sites := a.TermAs[Set[Nat]]("I ∪ {α, β, γ, δ}")
		gates := a.TermAs[Set[Nat]]("I ∪ {α, γ}")
		placed := a.TermAs[Set[B]]("image(«placing», I ∪ {α, β, γ, δ})")
		inner := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«wired»(V, α, γ, L)")
		middleLabels := a.TermAs[Set[Fun[Nat, Nat]]]("«middle»")
		label := a.TermAs[Fun[Nat, Fun[Nat, Nat]]]("number_label")

		finiteI := site_tensor.OnFinite.Read(onI)
		fresh := a.Have(
			"γ and δ lie outside I and apart from α and β",
			"γ ∉ I ∧ δ ∉ I ∧ γ ≠ α ∧ γ ≠ β ∧ δ ≠ α ∧ δ ≠ β",
			BySets(γOut, δOut))
		middleFinite := a.Have(
			"the middle values, among the finitely many values of G, give finitely many labels",
			"finite(«middle»)",
			By(
				finiteG,
				middle,
				finite_set.FiniteSubset.At(D, G),
				set_image.SimpleImage.At(label, D),
				finite_set.FiniteImage.At(label, D)))
		innerOn := a.Have(
			"V with the wire α–γ adjoined is a tensor on I and the wire's ends",
			"site_tensor_on(R, I ∪ {α, γ}, «wired»(V, α, γ, L))",
			By(onI, αOut, fresh, finiteL, Read(WiredOn, R).At(I, V, α, γ, L)))
		outer := a.Have(
			"δ and β lie outside I ∪ {α, γ}, and with them make the four ends and I",
			"β ∉ I ∪ {α, γ} ∧ δ ∉ I ∪ {α, γ} ∧ I ∪ {α, γ} ∪ {δ, β} = I ∪ {α, β, γ, δ}",
			BySets(βOut, αβ, γδ, fresh))
		wiresOn := a.Have(
			"with the wire δ–β adjoined as well it is a tensor on I and the four ends",
			"site_tensor_on(R, I ∪ {α, β, γ, δ}, «wires»)",
			By(
				innerOn,
				outer,
				middleFinite,
				Read(WiredOn, R).At(a.TermAs[Set[Nat]]("I ∪ {α, γ}"), inner, δ, β, middleLabels)))
		entriesIn := a.Have(
			"every entry, a finite sum over G of products of values of P and C, lies in the ring",
			"∀i r s j:num. «factored»(i, r, s, j) ∈ R.carrier",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("r")
				b.FixAs[Nat]("s")
				b.FixAs[Nat]("j")
				b.Show(
					"a finite sum of products of members of the ring",
					By(
						finiteG,
						factorsIn,
						comm_ring.MulIn.Read(R),
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)).At(
							G, b.TermAs[Fun[Nat, A]]("λg:num. P(j, r, g) * C(i, g, s)"))))
			}))
		termOn := a.Have(
			"the term is a tensor on I and the wire's ends",
			"site_tensor_on(R, I ∪ {α, β}, «term»(V, m, α, β, Q, L, «factored»))",
			By(
				onI,
				mInI,
				αOut,
				βOut,
				finiteL,
				entriesIn,
				Read(ExteriorTermOn, R).At(
					I,
					V,
					m,
					α,
					β,
					Q,
					L,
					a.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, A]]]("«factored»"))))
		finitely := a.Have(
			"the indices, the gates and the sites they sit at are finitely many",
			"finite(I ∪ {α, β, γ, δ}) ∧ finite(I ∪ {α, γ}) ∧ finite(image(«placing», I ∪ {α, β, γ, δ}))",
			By(
				finiteI,
				finite_set.FiniteUnion.At(I, a.TermAs[Set[Nat]]("{α, β, γ, δ}")),
				finite_set.FiniteUnion.At(I, a.TermAs[Set[Nat]]("{α, γ}")),
				finite_set.FiniteInsert.At(α, a.TermAs[Set[Nat]]("{β, γ, δ}")),
				finite_set.FiniteInsert.At(β, a.TermAs[Set[Nat]]("{γ, δ}")),
				finite_set.FiniteInsert.At(α, a.TermAs[Set[Nat]]("{γ}")),
				finite_set.FiniteInsert.At(γ, a.TermAs[Set[Nat]]("{δ}")),
				finite_set.FiniteSing.At(δ),
				finite_set.FiniteSing.At(γ),
				finite_set.FiniteImage.At(a.TermAs[Fun[Nat, B]]("«placing»"), sites)))
		sitesOf := a.Have(
			"the term with m moved to c, and the gates, sit at sites of the wired tensor",
			"image(«moved», I ∪ {α, β}) ⊆ image(«placing», I ∪ {α, β, γ, δ}) ∧ "+
				"image(«placing», I ∪ {α, γ}) ⊆ image(«placing», I ∪ {α, β, γ, δ})",
			BySets(fresh, mInI))
		gatesIn := a.Have(
			"every gate, a value of P or of C, one or zero, lies in the ring",
			"∀g:num. ∀s u:(num → num → num). «gate»(g, s, u) ∈ R.carrier",
			By(factorsIn, comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
		sitesAt := a.Have(
			"the wired placing puts m and β at p(β), γ and δ at c; with m moved, m sits at c and β at p(β)",
			"«placing»(m) = p(β) ∧ "+
				"«placing»(β) = p(β) ∧ "+
				"«placing»(γ) = c ∧ "+
				"«placing»(δ) = c ∧ "+
				"«moved»(m) = c ∧ "+
				"«moved»(β) = p(β)",
			By(mInI, βOut, fresh, γδ))
		sitesElsewhere := a.Have(
			"a gate at an index of I off m, or at α, sits at its index's site under p in both placings",
			"∀g:num. g ∈ I ∪ {α, γ} ∧ g ≠ γ ∧ g ≠ m ⇒ «placing»(g) = p(g) ∧ «moved»(g) = p(g)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("g")
				given := b.Assume()
				apart := b.Have(
					"g is none of γ, δ and m",
					"g ≠ γ ∧ g ≠ δ ∧ g ≠ m",
					BySets(given, fresh, γδ))
				b.Show(
					"so both placings send it where p does",
					By(apart))
			}))
		local := a.Have(
			"each gate reads only the labels the two tensors place at its site",
			Statement{
				Binders:    "∀g:num. ∀s u:(num → num → num).",
				Hypotheses: []string{"g ∈ I ∪ {α, γ}"},
				Conclusion: "«gate»(g, s, u) = " +
					"«gate»(g, «at»(«moved», s, «placing»(g)), «at»(«placing», u, «placing»(g)))",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[Nat]("g")
				b.FixAs[Fun2[Nat, Nat, Nat]]("s")
				b.FixAs[Fun2[Nat, Nat, Nat]]("u")
				inGates := b.Assume()
				b.Cases(b.Term("g = γ"))
				b.When(
					"the factor C sits at c, where the term places m and the wired tensor γ and δ",
					func(c *Argument, atγ Fact) {
						c.Show(
							"it reads s at m and u at δ and γ",
							By(atγ, sitesAt))
					})
				b.Otherwise(
					"any other gate sits at the site of its own index",
					func(c *Argument, notγ Fact) {
						c.Cases(c.Term("g = m"))
						c.When(
							"the factor P sits at p(β), where both tensors place β and the wired tensor m",
							func(d *Argument, atM Fact) {
								d.Show(
									"it reads u at m and β and s at β",
									By(notγ, atM, sitesAt))
							})
						c.Otherwise(
							"a gate at another index g of I or at α reads s and u at g, placed at p(g) by both",
							func(d *Argument, notM Fact) {
								d.Show(
									"it reads s and u at g",
									By(notγ, notM, inGates, sitesElsewhere.At(g)))
							})
					})
			}))
		formula := a.Have(
			"the term's coefficient at a choice t sums, over the wired "+
				"choices u, the product of the gates times the wired coefficient",
			Statement{
				Binders: "∀t:(num → num → num).",
				Hypotheses: []string{
					"t ∈ indexed_functions(I ∪ {α, β}, λi:num. λk:num. 0, «term»(V, m, α, β, Q, L, «factored»).labels)",
				},
				Conclusion: "«term»(V, m, α, β, Q, L, «factored»).coeff(t) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    «wiredChoices», " +
					"    λu:(num → num → num). «weight»(t, u) * «wires».coeff(u))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("t")
				chosen := b.Assume()
				products := comm_ring.MulMonoidOn.Read(R)
				sums := comm_ring.AddMonoidOn.Read(R)
				noLabel := b.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0")
				numbers := b.TermAs[Set[Nat]]("{j:num | j < Q}")
				pairSet := b.TermAs[Set[Prod[Nat, Nat]]]("«pairs»")
				spreads := b.TermAs[Set[Fun2[Nat, Nat, Nat]]]("«spreads»(t)")
				wiredChoices := b.TermAs[Set[Fun2[Nat, Nat, Nat]]]("«wiredChoices»")
				wiredLabels := b.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«wires».labels")
				spreadOf := b.TermAs[Fun[Prod[Nat, Nat], Fun2[Nat, Nat, Nat]]](
					"λq:prod(num, num). «spread»(t, fst(q), snd(q))")
				summand := b.TermAs[Fun[Fun2[Nat, Nat, Nat], A]](
					"λu:(num → num → num). «weight»(t, u) * «wires».coeff(u)")

				coefficientsIn := b.Have(
					"every coefficient of V lies in the ring",
					"∀z:(num → num → num). V.coeff(z) ∈ R.carrier",
					By(onI, site_tensor.OnCoeffIn.Read(R)))
				wiresIn := b.Have(
					"every wired coefficient lies in the ring",
					"∀u:(num → num → num). «wires».coeff(u) ∈ R.carrier",
					By(wiresOn, site_tensor.OnCoeffIn.Read(R)))

				mSite := b.Have(
					"m is an index of the wired tensor",
					"m ∈ I ∪ {α, β, γ, δ}",
					BySets(mInI))

				// The labels of t: those of L at the wire's ends, V's on I, λk. 0
				// elsewhere.
				choice := b.Conjuncts(
					b.Unfolded(chosen, indexed_functions.IndexedFunctionsDef),
					"t carries one of the term's labels at each of its indices",
					"and the one label λk. 0 elsewhere")
				onT, offT := choice[0], choice[1]
				tLabels := b.Conjuncts(
					b.Have(
						"the term's labels are those of L at α and β and V's on I",
						"t(α) ∈ L ∧ t(β) ∈ L ∧ (∀i:num. i ∈ I ⇒ t(i) ∈ V.labels(i))",
						BySets(onT, αOut, βOut)),
					"t carries a label of L at α",
					"and at β",
					"and V's labels on I")
				labelsOfNumbers := b.Have(
					"the labels of the numbers below Q are V's at m, those of the middle values the middle wire's",
					"(∀j:num. j < Q ⇒ number_label(j) ∈ V.labels(m)) ∧ (∀e:num. e ∈ D ⇒ number_label(e) ∈ «middle»)",
					BySets(mLabels))

				// The spread choices: their labels, and the wired labels they carry.
				spreadAt := b.Have(
					"the spread choice of j and e carries the label of "+
						"j at m, that of e on the wire δ–β and t(α) on α–γ",
					"∀j e:num. "+
						"    «spread»(t, j, e, m) = number_label(j) ∧ "+
						"    «spread»(t, j, e, δ) = number_label(e) ∧ "+
						"    «spread»(t, j, e, β) = number_label(e) ∧ "+
						"    «spread»(t, j, e, γ) = t(α) ∧ "+
						"    «spread»(t, j, e, α) = t(α)",
					By(mInI, fresh, αOut, βOut, αβ, γδ))
				spreadOff := b.Have(
					"and t's label at every other index",
					"∀j e i:num. i ≠ m ∧ i ≠ δ ∧ i ≠ β ∧ i ≠ γ ⇒ «spread»(t, j, e, i) = t(i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.FixAs[Nat]("e")
						c.FixAs[Nat]("i")
						apart := c.Assume()
						c.Show(
							"i is none of the indices the spread choice changes",
							By(apart))
					}))
				spreadLabels := b.Have(
					"at an index of the wired tensor the spread choice carries one of its labels",
					"∀j e i:num. j < Q ∧ e ∈ D ∧ i ∈ I ∪ {α, β, γ, δ} ⇒ «spread»(t, j, e, i) ∈ «wires».labels(i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.FixAs[Nat]("e")
						c.FixAs[Nat]("i")
						given := c.Assume()
						index := c.Have(
							"i is an index of I, or one of the four ends",
							"i ∈ I ∨ i = α ∨ i = β ∨ i = γ ∨ i = δ",
							BySets(given))
						// K's equation, read pointwise, hands the closer membership in «middle».
						c.Let("K", c.Term("«middle»"))
						c.Show(
							"a middle label on the wire δ–β, one of L on α–γ, V's labels on I",
							By(index, given, labelsOfNumbers, tLabels[0], tLabels[2], fresh, mInI, αOut, βOut, αβ, γδ))
					}))
				outsideSites := b.Have(
					"an index outside the wired tensor's is none of m, γ, δ, β, and lies outside I and the wire's ends",
					"∀i:num. i ∉ I ∪ {α, β, γ, δ} ⇒ i ∉ I ∪ {α, β} ∧ i ≠ m ∧ i ≠ γ ∧ i ≠ δ ∧ i ≠ β",
					BySets(mInI))
				spreadOutside := b.Have(
					"there the spread choice carries t's label, λk. 0",
					"∀j e i:num. i ∉ I ∪ {α, β, γ, δ} ⇒ «spread»(t, j, e, i) = λk:num. 0",
					By(outsideSites, spreadOff, offT))
				spreadIn := b.Have(
					"so the spread choice of a number below Q and a middle value is a choice of the wired labels",
					"∀j e:num. j < Q ∧ e ∈ D ⇒ «spread»(t, j, e) ∈ «wiredChoices»",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						e := c.FixAs[Nat]("e")
						given := c.Assume()
						c.Show(
							"it carries a wired label at each index of the wired tensor, and λk. 0 elsewhere",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							By(given, spreadLabels.At(j, e), spreadOutside.At(j, e)))
					}))
				sameSpread := b.Have(
					"two pairs with the same spread choice are one: its labels at m and β give back j and e",
					"∀q r:prod(num, num). «spread»(t, fst(q), snd(q)) = «spread»(t, fst(r), snd(r)) ⇒ q = r",
					Derive(func(c *Argument) {
						q := c.FixAs[Prod[Nat, Nat]]("q")
						r := c.FixAs[Prod[Nat, Nat]]("r")
						same := c.Assume()
						labelsAgree := c.Have(
							"read at m and at β the two spread choices carry the same labels of numbers",
							"number_label(fst(q)) = number_label(fst(r)) ∧ number_label(snd(q)) = number_label(snd(r))",
							By(
								same,
								spreadAt.At(c.TermAs[Nat]("fst(q)"), c.TermAs[Nat]("snd(q)")),
								spreadAt.At(c.TermAs[Nat]("fst(r)"), c.TermAs[Nat]("snd(r)"))))
						c.Show(
							"read at place 0 the labels give the numbers, so the pairs agree",
							By(labelsAgree, site_tensor.NumberLabelDef, pairs.PairEta.At(q), pairs.PairEta.At(r)))
					}))
				oneToOne := b.Have(
					"so spreading is one-to-one on the pairs",
					"injective_on(«pairs», λq:prod(num, num). «spread»(t, fst(q), snd(q)))",
					Unfold(functions.InjectiveOnDef),
					By(sameSpread))

				// The wired coefficient, and its value at a spread choice.
				clearedEnds := b.Have(
					"clearing the ends of the wire δ–β leaves a choice's labels at α and γ",
					"∀u:(num → num → num). "+
						"    COND(α = δ ∨ α = β, λk:num. 0, u(α)) = u(α) ∧ COND(γ = δ ∨ γ = β, λk:num. 0, u(γ)) = u(γ)",
					By(fresh, αβ, γδ))
				wiresCoefficient := b.Have(
					"the wired coefficient at u is V's at u with the four ends cleared, "+
						"where both wires carry one of their labels, and zero elsewhere",
					"∀u:(num → num → num). "+
						"    «wires».coeff(u) = "+
						"    COND(u(δ) ∈ «middle» ∧ u(δ) = u(β), "+
						"        COND(u(α) ∈ L ∧ u(α) = u(γ), "+
						"            V.coeff( "+
						"                λi:num. COND(i = α ∨ i = γ, λk:num. 0, COND(i = δ ∨ i = β, λk:num. 0, u(i)))), "+
						"            R.zero), "+
						"        R.zero)",
					Derive(func(c *Argument) {
						c.FixAs[Fun2[Nat, Nat, Nat]]("u")
						c.Show(
							"the two wired coefficients, the inner one read at the choice with δ and β cleared",
							Simp(Fwd(site_tensor.SiteCoeffDef), Fwd(clearedEnds)),
							Refl())
					}))
				cleared := b.Have(
					"the spread choice of j and e with the four ends cleared "+
						"is t with the label of j at m and its ends cleared",
					"∀j e:num. "+
						"    (λi:num. "+
						"        COND(i = α ∨ i = γ, λk:num. 0, COND(i = δ ∨ i = β, λk:num. 0, «spread»(t, j, e, i)))) = "+
						"    «relabelled»(t, j)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.FixAs[Nat]("e")
						c.Show(
							"at γ and δ, outside I and the wire's ends, t carries λk. 0 too",
							Funext(),
							By(offT.At(γ), offT.At(δ), γOut, δOut, mInI, αOut, βOut, fresh, γδ))
					}))
				wiresAtSpread := b.Have(
					"at the spread choice both wires carry one of their "+
						"labels, so the wired coefficient is V's with j at m",
					"∀j e:num. j < Q ∧ e ∈ D ⇒ «wires».coeff(«spread»(t, j, e)) = V.coeff(«relabelled»(t, j))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						e := c.FixAs[Nat]("e")
						given := c.Assume()
						c.Show(
							"the wire δ–β carries the label of the middle value e, and α–γ carries t(α), a label of L",
							By(
								given,
								wiresCoefficient.At(c.TermAs[Fun2[Nat, Nat, Nat]]("«spread»(t, j, e)")),
								spreadAt.At(j, e),
								labelsOfNumbers,
								tLabels[0],
								cleared.At(j, e)))
					}))

				// The gates: their product at a spread choice.
				finiteGates := b.Have(
					"the gates are finiteRanges many",
					"finite(I ∪ {α, γ})",
					By(
						finiteI,
						finite_set.FiniteUnion.At(I, b.TermAs[Set[Nat]]("{α, γ}")),
						finite_set.FiniteInsert.At(α, b.TermAs[Set[Nat]]("{γ}")),
						finite_set.FiniteSing.At(γ)))
				special := b.Have(
					"γ is a gate, and m a gate other than γ",
					"γ ∈ I ∪ {α, γ} ∧ m ∈ delete(I ∪ {α, γ}, γ) ∧ finite(delete(I ∪ {α, γ}, γ))",
					BySets(finiteGates, mInI, fresh, finite_set.FiniteDeleteImp))
				gateFactors := b.Have(
					"the product of the gates splits off the gates at γ and at m",
					"∀u:(num → num → num). "+
						"    «weight»(t, u) = "+
						"    «gate»(γ, t, u) * "+
						"    («gate»(m, t, u) * module_sum(R.mul, R.one, «otherGates», λg:num. «gate»(g, t, u)))",
					Derive(func(c *Argument) {
						c.FixAs[Fun2[Nat, Nat, Nat]]("u")
						factors := c.TermAs[Fun[Nat, A]]("λg:num. «gate»(g, t, u)")
						c.Show(
							"split the gate at γ off the product, then the gate at m",
							By(
								finiteGates,
								special,
								gatesIn,
								finite_sum.ModuleSumDelete.Read(products).At(gates, γ, factors),
								finite_sum.ModuleSumDelete.Read(products).At(
									c.TermAs[Set[Nat]]("delete(I ∪ {α, γ}, γ)"), m, factors)))
					}))
				gatesAtSpread := b.Have(
					"at the spread choice the gate at γ is C from t(α) to e, the gate at m is P from e by j",
					"∀j e:num. "+
						"    «gate»(γ, t, «spread»(t, j, e)) = C(t(m, 0), e, t(α, 0)) ∧ "+
						"    «gate»(m, t, «spread»(t, j, e)) = P(j, t(β, 0), e)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						e := c.FixAs[Nat]("e")
						c.Show(
							"the labels of j and e read j and e at place 0",
							By(mInI, fresh, spreadAt.At(j, e), site_tensor.NumberLabelDef))
					}))
				otherGatesPass := b.Have(
					"every other gate compares t's label with itself at the spread choice, and is one",
					"∀j e g:num. g ∈ «otherGates» ⇒ «gate»(g, t, «spread»(t, j, e)) = R.one",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						e := c.FixAs[Nat]("e")
						g := c.FixAs[Nat]("g")
						other := c.Assume()
						apart := c.Have(
							"such a gate sits at an index of I or at α, none of m, δ, β, γ",
							"g ≠ m ∧ g ≠ δ ∧ g ≠ β ∧ g ≠ γ",
							BySets(other, fresh, βOut, αβ))
						c.Show(
							"there the spread choice carries t's label",
							By(apart, spreadOff.At(j, e, g)))
					}))
				weightAtSpread := b.Have(
					"so the product of the gates at the spread choice is the entry through e",
					"∀j e:num. «weight»(t, «spread»(t, j, e)) = «entry»(t, j, e)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						e := c.FixAs[Nat]("e")
						spread := c.TermAs[Fun2[Nat, Nat, Nat]]("«spread»(t, j, e)")
						ones := c.Have(
							"the other gates multiply to one",
							"module_sum(R.mul, R.one, «otherGates», λg:num. «gate»(g, t, «spread»(t, j, e))) = R.one",
							By(
								special,
								otherGatesPass.At(j, e),
								finite_set.FiniteDeleteImp,
								finite_sum.ModuleSumIdentity.Read(products)))
						c.Show(
							"C times P times one",
							ByArith(
								R,
								gateFactors.At(spread),
								gatesAtSpread.At(j, e),
								ones,
								factorsIn.At(c.TermAs[Nat]("t(m, 0)"), e, c.TermAs[Nat]("t(α, 0)")),
								factorsIn.At(j, c.TermAs[Nat]("t(β, 0)"), e)))
					}))

				// Membership in the ring, and finiteness, of what the sums run over.
				weightIn := b.Have(
					"every product of gates lies in the ring",
					"∀u:(num → num → num). «weight»(t, u) ∈ R.carrier",
					By(finiteGates, gatesIn, finite_sum.ModuleSumIn.Read(products)))
				termsIn := b.Have(
					"so every term of the network sum lies in the ring",
					"∀u:(num → num → num). «weight»(t, u) * «wires».coeff(u) ∈ R.carrier",
					By(weightIn, wiresIn, comm_ring.MulIn.Read(R)))
				spreadTermsIn := b.Have(
					"in particular every term at a spread choice",
					"∀j e:num. «weight»(t, «spread»(t, j, e)) * «wires».coeff(«spread»(t, j, e)) ∈ R.carrier",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.FixAs[Nat]("e")
						c.Show(
							"a term of the network sum",
							By(termsIn.At(c.TermAs[Fun2[Nat, Nat, Nat]]("«spread»(t, j, e)"))))
					}))
				entryProductsIn := b.Have(
					"as does every entry, alone and times a coefficient of V",
					"∀j g:num. ∀z:(num → num → num). "+
						"    «entry»(t, j, g) ∈ R.carrier ∧ «entry»(t, j, g) * V.coeff(z) ∈ R.carrier",
					By(coefficientsIn, factorsIn, comm_ring.MulIn.Read(R)))
				finiteRanges := b.Have(
					"the numbers below Q, the middle values, their pairs and the wired choices are finiteRanges many",
					"finite({j:num | j < Q}) ∧ finite(D) ∧ finite(«pairs») ∧ finite(«wiredChoices»)",
					By(
						num_segment.FiniteBelowStrict.At(Q),
						finiteG,
						middle,
						finite_set.FiniteSubset.At(D, G),
						site_tensor.OnFinite.Read(wiresOn),
						site_tensor.OnLabelsFinite.Read(wiresOn),
						finite_set.FiniteProduct.At(numbers, D),
						indexed_functions.IndexedFunctionsFinite.At(sites, noLabel, wiredLabels)))

				// Off the spread choices the network sum's terms vanish.
				offSpread := b.Have(
					"at a wired choice that is no spread choice some gate "+
						"fails, or a wire's ends disagree, and the term is zero",
					Statement{
						Binders: "∀u:(num → num → num).",
						Hypotheses: []string{
							"u ∈ «wiredChoices»",
							"u ∉ «spreads»(t)",
						},
						Conclusion: "«weight»(t, u) * «wires».coeff(u) = R.zero",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[Fun2[Nat, Nat, Nat]]("u")
						given := c.Conjuncts(
							c.Assume(),
							"u is a choice of the wired labels",
							"and no spread choice")
						c.Cases(c.Term("u(δ) ∈ «middle» ∧ u(δ) = u(β) ∧ u(α) ∈ L ∧ u(α) = u(γ)"))
						c.When(
							"where both wires' ends agree on labels of their own, some gate fails",
							func(d *Argument, ends Fact) {
								passing := d.Have(
									"a choice whose wires' ends agree and which carries "+
										"t's labels at α and on I off m is a spread choice",
									"u(α) = t(α) ∧ (∀i:num. i ∈ I ∧ i ≠ m ⇒ u(i) = t(i)) ⇒ u ∈ «spreads»(t)",
									Derive(func(f *Argument) {
										passes := f.Assume()
										atM := f.Have(
											"u carries one of V's labels at m, an index of I",
											"u(m) ∈ V.labels(m)",
											By(
												given[0],
												mSite,
												mInI,
												fresh,
												αOut,
												βOut,
												indexed_functions.IndexedFunctionsCoordinate.At(sites, noLabel, wiredLabels, m, u)))
										j, jLabel := f.UnpackAs[Nat](f.Simplified(atM, Fwd(mLabels)), "j")
										e, eLabel := f.UnpackAs[Nat](
											f.Have(
												"and the label of a middle value at β, as at δ",
												"u(β) ∈ «middle»",
												By(Normalized, ends)),
											"e")
										inPairs := f.Have(
											"the pair of j and e is one of the pairs",
											"j < Q ∧ e ∈ D ∧ (j, e) ∈ «pairs»",
											BySets(jLabel, eLabel, set_product.InCross))
										pointwise := f.Have(
											"on the wired tensor's indices u carries the labels of the pair's spread choice",
											"∀i:num. i ∈ I ∪ {α, β, γ, δ} ⇒ u(i) = «spread»(t, j, e, i)",
											Derive(func(h *Argument) {
												i := h.FixAs[Nat]("i")
												inSites := h.Assume()
												index := h.Have(
													"i is an index of I, or one of the four ends",
													"i ∈ I ∨ i = α ∨ i = β ∨ i = γ ∨ i = δ",
													BySets(inSites))
												h.Show(
													"at m the label of j, on the wires those of e and t(α), elsewhere t's",
													By(index, ends, passes, jLabel, eLabel, spreadAt.At(j, e), spreadOff.At(j, e, i), mInI, fresh))
											}))
										same := f.Have(
											"so u is the spread choice of the pair",
											"u = «spread»(t, j, e)",
											By(
												given[0],
												pointwise,
												inPairs,
												spreadIn.At(j, e),
												indexed_functions.IndexedFunctionsExtensional.At(
													sites,
													noLabel,
													wiredLabels,
													u,
													f.TermAs[Fun2[Nat, Nat, Nat]]("«spread»(t, j, e)"))))
										pairSpread := f.Have(
											"the pair of j and e spreads to the spread choice of j and e",
											"«spread»(t, fst((j, e)), snd((j, e))) = «spread»(t, j, e)",
											By(pairs.Fst.At(j, e), pairs.Snd.At(j, e)))
										f.Show(
											"which is one of the spread choices of the pairs",
											By(same, pairSpread, inPairs, set_basic.InImage.At(spreadOf, pairSet, u)))
									}))
								mismatch := d.Have(
									"u is no spread choice, so it differs from t at α or at an index of I off m",
									"u(α) ≠ t(α) ∨ (∃i:num. i ∈ I ∧ i ≠ m ∧ u(i) ≠ t(i))",
									By(given[1], passing))
								g, failing := d.ObtainAs[Nat](
									"and the gate there compares two different labels",
									"∃g:num. (g ∈ I ∨ g = α) ∧ «gate»(g, t, u) = R.zero",
									By(mismatch, mInI, fresh, αOut))
								atGate := d.Have(
									"it is one of the gates",
									"g ∈ I ∪ {α, γ}",
									BySets(failing))
								vanishingWeight := d.Have(
									"a failing gate makes the product of the gates zero",
									"«weight»(t, u) = R.zero",
									By(
										failing,
										atGate,
										finiteGates,
										gatesIn,
										comm_ring.MulLeftZeroOn.Read(R),
										Read(finite_sum.ModuleSumAbsorbing, products).At(
											gates,
											g,
											d.TermAs[A]("R.zero"),
											d.TermAs[Fun[Nat, A]]("λh:num. «gate»(h, t, u)"))))
								d.Show(
									"and zero times the wired coefficient is zero",
									By(vanishingWeight, wiresIn.At(u), comm_ring.MulLeftZeroOn.Read(R)))
							})
						c.Otherwise(
							"elsewhere the wired coefficient is zero",
							func(d *Argument, apart Fact) {
								// K's equation, read pointwise, hands the closer membership in «middle».
								d.Let("K", d.Term("«middle»"))
								d.Show(
									"and the product of the gates times zero is zero",
									By(apart, wiresCoefficient.At(u), weightIn.At(u), comm_ring.MulRightZeroOn.Read(R)))
							})
					}))
				pairsIn := b.Have(
					"the spread choice of each pair is a choice of the wired labels",
					"∀q:prod(num, num). q ∈ «pairs» ⇒ «spread»(t, fst(q), snd(q)) ∈ «wiredChoices»",
					Derive(func(c *Argument) {
						q := c.FixAs[Prod[Nat, Nat]]("q")
						inPairs := c.Assume()
						parts := c.Have(
							"a pair is a number below Q and a middle value",
							"fst(q) < Q ∧ snd(q) ∈ D",
							By(inPairs, set_product.InCrossProjections.At(numbers, D, q)))
						c.Show(
							"whose spread choice is a choice of the wired labels",
							By(parts, spreadIn.At(c.TermAs[Nat]("fst(q)"), c.TermAs[Nat]("snd(q)"))))
					}))
				spreadsIn := b.Have(
					"so the spread choices of the pairs are choices of the wired labels",
					"«spreads»(t) ⊆ «wiredChoices»",
					By(pairsIn, set_image.ImageSubsetIff.At(spreadOf, pairSet, wiredChoices)))

				// The term's coefficient, by its two sums, against the network sum.
				distribute := b.Have(
					"V's coefficient multiplies each term of the sum over G",
					"∀j:num. "+
						"    module_sum(R.add, R.zero, G, «entry»(t, j)) * V.coeff(«relabelled»(t, j)) = "+
						"    module_sum(R.add, R.zero, G, λg:num. «entry»(t, j, g) * V.coeff(«relabelled»(t, j)))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						coefficient := c.MemberOf[on.R](
							c.TermAs[A]("V.coeff(«relabelled»(t, j))"),
							coefficientsIn.At(c.TermAs[Fun2[Nat, Nat, Nat]]("«relabelled»(t, j)")))
						c.Show(
							"a sum times a member of the ring is the sum of the multiples",
							By(
								finiteG,
								entryProductsIn,
								ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(R)).At(
									G,
									coefficient,
									c.TermAs[Fun[Nat, A]]("«entry»(t, j)"))))
					}))
				offMiddle := b.Have(
					"at a value of G that is no middle value the term vanishes, C being zero",
					"∀j g:num. g ∈ G ∧ g ∉ D ⇒ «entry»(t, j, g) * V.coeff(«relabelled»(t, j)) = R.zero",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						g := c.FixAs[Nat]("g")
						off := c.Assume()
						c.Show(
							"C from t(α), a label of L, vanishes at g, and with it the term",
							By(
								off,
								tLabels[0],
								vanishing.At(c.TermAs[Nat]("t(m, 0)"), g, c.TermAs[Fun[Nat, Nat]]("t(α)")),
								coefficientsIn,
								factorsIn.At(j, c.TermAs[Nat]("t(β, 0)"), g),
								comm_ring.MulRightZeroOn.Read(R),
								comm_ring.MulLeftZeroOn.Read(R)))
					}))
				support := b.Have(
					"off the middle values the terms vanish",
					"∀j:num. "+
						"    module_sum(R.add, R.zero, G, λg:num. «entry»(t, j, g) * V.coeff(«relabelled»(t, j))) = "+
						"    module_sum(R.add, R.zero, D, λg:num. «entry»(t, j, g) * V.coeff(«relabelled»(t, j)))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"a value of G that is no middle value kills C",
							By(
								finiteG,
								middle,
								entryProductsIn,
								offMiddle.At(j),
								finite_sum.ModuleSumSupport.Read(comm_ring.AddMonoidOn.Read(R)).At(
									G,
									D,
									c.TermAs[Fun[Nat, A]]("λg:num. «entry»(t, j, g) * V.coeff(«relabelled»(t, j))"))))
					}))
				termwise := b.Have(
					"each term over the middle values is the network sum's term at the spread choice",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < Q"},
						Conclusion: "module_sum(R.add, " +
							"    R.zero, " +
							"    D, " +
							"    λe:num. «entry»(t, j, e) * V.coeff(«relabelled»(t, j))) = " +
							"module_sum(R.add, " +
							"    R.zero, " +
							"    D, " +
							"    λe:num. «weight»(t, «spread»(t, j, e)) * «wires».coeff(«spread»(t, j, e)))",
					},
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						below := c.Assume()
						terms := c.Have(
							"at each middle value e the entry times V's coefficient "+
								"is the gates' product times the wired coefficient",
							Statement{
								Binders:    "∀e:num.",
								Hypotheses: []string{"e ∈ D"},
								Conclusion: "«entry»(t, j, e) * V.coeff(«relabelled»(t, j)) = " +
									"«weight»(t, «spread»(t, j, e)) * «wires».coeff(«spread»(t, j, e))",
							},
							Derive(func(d *Argument) {
								e := d.FixAs[Nat]("e")
								inMiddle := d.Assume()
								d.Show(
									"at the spread choice of j and e",
									By(below, inMiddle, weightAtSpread.At(j, e), wiresAtSpread.At(j, e)))
							}))
						c.Show(
							"term by term",
							By(terms, finite_sum.ModuleSumCongruence))
					}))
				b.Show(
					"the term's coefficient at t is the network sum",
					CalcEq(
						Leg(
							b.TermAs[A]("module_sum(R.add, "+
								"    R.zero, "+
								"    {j:num | j < Q}, "+
								"    λj:num. module_sum(R.add, R.zero, G, «entry»(t, j)) * V.coeff(«relabelled»(t, j)))"),
							"t carries one of V's labels at m and labels of L at the wire's ends, and the entry factors",
							Simp(Fwd(site_tensor.SiteCoeffDef)),
							By(tLabels[0], tLabels[1], tLabels[2], mInI)),
						Leg(
							b.TermAs[A]("module_sum(R.add, "+
								"    R.zero, "+
								"    {j:num | j < Q}, "+
								"    λj:num. "+
								"        module_sum(R.add, R.zero, G, λg:num. «entry»(t, j, g) * V.coeff(«relabelled»(t, j))))"),
							"V's coefficient multiplies each term of the inner sum",
							By(distribute, finite_sum.ModuleSumCongruence)),
						Leg(
							b.TermAs[A]("module_sum(R.add, "+
								"    R.zero, "+
								"    {j:num | j < Q}, "+
								"    λj:num. "+
								"        module_sum(R.add, R.zero, D, λe:num. «entry»(t, j, e) * V.coeff(«relabelled»(t, j))))"),
							"only the middle values count",
							By(support, finite_sum.ModuleSumCongruence)),
						Leg(
							b.TermAs[A]("module_sum(R.add, "+
								"    R.zero, "+
								"    {j:num | j < Q}, "+
								"    λj:num. "+
								"        module_sum(R.add, "+
								"            R.zero, "+
								"            D, "+
								"            λe:num. «weight»(t, «spread»(t, j, e)) * «wires».coeff(«spread»(t, j, e))))"),
							"each term is the network sum's term at a spread choice",
							By(termwise, finite_sum.ModuleSumCongruence)),
						Leg(
							b.TermAs[A]("module_sum(R.add, "+
								"    R.zero, "+
								"    «pairs», "+
								"    λq:prod(num, num). "+
								"        «weight»(t, «spread»(t, fst(q), snd(q))) * «wires».coeff(«spread»(t, fst(q), snd(q))))"),
							"the double sum is the sum over the pairs",
							By(
								finiteRanges,
								spreadTermsIn,
								Read(finite_sum.ModuleSumCross, sums).At(
									numbers,
									D,
									b.TermAs[Fun2[Nat, Nat, A]](
										"λj:num. λe:num. «weight»(t, «spread»(t, j, e)) * «wires».coeff(«spread»(t, j, e))")))),
						Leg(
							b.TermAs[A](
								"module_sum(R.add, R.zero, «spreads»(t), λu:(num → num → num). «weight»(t, u) * «wires».coeff(u))"),
							"spreading is one-to-one on the pairs",
							By(
								finiteRanges,
								oneToOne,
								spreadTermsIn,
								finite_sum.ModuleSumImage.Read(sums).At(pairSet, spreadOf, summand))),
						FinalLeg(
							"every other choice of the wired labels adds nothing",
							By(
								finiteRanges,
								spreadsIn,
								termsIn,
								offSpread,
								finite_sum.ModuleSumSupport.Read(sums).At(wiredChoices, spreads, summand)))))
			}))
		a.Show(
			"the gates at the indices of I, at α and at γ, each at its site, take the wired tensor to the term",
			By(
				termOn,
				wiresOn,
				finitely,
				sitesOf,
				gatesIn,
				local,
				formula,
				set_order.SubsetRefl.At(placed),
				Read(index_placement.NetworkRestriction, R).At(
					a.TermAs[Set[Nat]]("I ∪ {α, β}"),
					sites,
					gates,
					placed,
					a.TermAs[site_tensor.SiteTensor[A, Nat]]("«term»(V, m, α, β, Q, L, «factored»)"),
					a.TermAs[site_tensor.SiteTensor[A, Nat]]("«wires»"),
					a.TermAs[Fun[Nat, B]]("«moved»"),
					a.TermAs[Fun[Nat, B]]("«placing»"),
					a.TermAs[Fun[Nat, B]]("«placing»"),
					a.TermAs[Fun3[Nat, Fun2[Nat, Nat, Nat], Fun2[Nat, Nat, Nat], A]]("«gate»"))))
	}),
})}
