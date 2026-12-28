package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// DeckTableBounds — the tables of a deck, summed from its full records, are the tables a
// compression round reads: let finitely many full records j lie above the records ν(j), carry a
// label ℓ(j, p) at each port and weigh ω(j), and let the table g(r) of a record, at a word y that
// vanishes at the ports of r whose socket is its own reverse, be the total weight of the full
// records above r whose labels at the other ports are y, and 0 at every other word. Then g is a
// table of the weight identity (DeckTableWeight), and when a record r of R has at most
// 2^((θ(r) + 1)w) full records above it, each of weight at most 2^((θ(r) + 1)w), with labels below
// 2^((K + 1)·2w), and below 2^(2w) at heat 0, the table of r is at most 2^((θ(r) + 1)·2w) in size,
// vanishes where a port label reaches 2^((K + 1)·2w), or 2^(2w) at heat 0, and has at most
// 2^((θ(r) + 1)w) states.
// The size is the number of full records above r times the bound on their weights. Where a port
// label reaches a bound, the port is not self-reversed, the word vanishing there, and no full record
// above r carries the label, so the sum is empty. A state is the word of a full record above r,
// read as 0 at the self-reversed ports and from port 4 on, so the states lie in the image of those
// records.
var DeckTableBounds = deckTableBoundsThm{family.Add(registry.ProofEntry{
	Name: "DeckTableBounds",
	Key:  "prop_a5deca5f1720cbf9",
	Reading: "R is the set of records of a deck with sockets κ and heats θ, and Q holds its " +
		"full records: j lies above the record ν(j), carries the label ℓ(j, p) at port p and " +
		"weighs ω(j). A port of a record is self-reversed when its socket is its own reverse. " +
		"The table g(r) reads a word y at the four ports only: it is 0 unless y vanishes at the " +
		"self-reversed ports of r, and then the total weight of the full records above r that " +
		"carry y at the other ports, whatever they carry at the self-reversed ones. The states " +
		"of a table are the words, 0 from port 4 on, where it does not vanish.",
	Build: family.Theorem(Statement{
		Binders: "∀K w:num. " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀R:set(A). " +
			"∀θ:(A → num). " +
			"∀Q:set(D). " +
			"∀ν:(D → A). " +
			"∀ℓ:(D → num → num). " +
			"∀ω:(D → int). " +
			"∀g:(A → (num → num) → int).",
		Hypotheses: []string{
			"finite(Q)",
			"∀r:A. r ∈ R ⇒ card(«fibre»(r)) ≤ 2 ^ ((θ(r) + 1) * w)",
			"∀j:D. j ∈ Q ⇒ |ω(j)| ≤ 2 ^ ((θ(ν(j)) + 1) * w)",
			"∀j:D. ∀p:num. j ∈ Q ∧ p < 4 ⇒ ℓ(j, p) < 2 ^ ((K + 1) * (2 * w))",
			"∀j:D. ∀p:num. j ∈ Q ∧ p < 4 ∧ θ(ν(j)) = 0 ⇒ ℓ(j, p) < 2 ^ (2 * w)",
			"∀r:A. ∀y:(num → num). " +
				"    g(r, y) = COND(∀p:num. p < 4 ∧ «loop»(r, p) ⇒ y(p) = 0, Σ_{j∈«above»(r, y)} ω(j), 0)",
		},
		Conclusion: "(∀r:A. ∀y:(num → num). " +
			"    (∀p:num. p < 4 ∧ «loop»(r, p) ⇒ y(p) = 0) ⇒ g(r, y) = Σ_{j∈«above»(r, y)} ω(j)) ∧ " +
			"(∀r:A. ∀y:(num → num). r ∈ R ⇒ |g(r, y)| ≤ 2 ^ ((θ(r) + 1) * (2 * w))) ∧ " +
			"(∀r:A. ∀y:(num → num). ∀p:num. r ∈ R ∧ p < 4 ∧ 2 ^ ((K + 1) * (2 * w)) ≤ y(p) ⇒ g(r, y) = 0) ∧ " +
			"(∀r:A. ∀y:(num → num). ∀p:num. r ∈ R ∧ θ(r) = 0 ∧ p < 4 ∧ 2 ^ (2 * w) ≤ y(p) ⇒ g(r, y) = 0) ∧ " +
			"(∀r:A. r ∈ R ⇒ finite(«states»(g(r))) ∧ card(«states»(g(r))) ≤ 2 ^ ((θ(r) + 1) * w))",
		Abbrev: Abbrev{
			{Name: "loop", Text: "λr:A. λp:num. κ(r, p) = pair_swap(κ(r, p))"},
			{Name: "fibre", Text: "λr:A. {j:D | j ∈ Q ∧ ν(j) = r}"},
			{Name: "above", Text: "λr:A. λy:(num → num). " +
				"    {j:D | j ∈ Q ∧ ν(j) = r ∧ (∀p:num. p < 4 ∧ ¬«loop»(r, p) ⇒ ℓ(j, p) = y(p))}"},
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
		},
	},
		func(
			a *Argument,
			K, w *Expr[Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			R *Expr[Set[A]],
			θ *Arrow[A, Nat],
			Q *Expr[Set[D]],
			ν *Arrow[D, A],
			ℓ *Arrow2[D, Nat, Nat],
			ω *Arrow[D, Int],
			g *Arrow2[A, Fun[Nat, Nat], Int],
			finiteQ, fibreBound, weightBound, labelled, coldLabelled, defined Fact,
		) {
			on := a.Have(
				"at a word that vanishes at the self-reversed ports, "+
					"the table is the sum over the full records carrying it",
				Statement{
					Binders:    "∀r:A. ∀y:(num → num).",
					Hypotheses: []string{"∀p:num. p < 4 ∧ «loop»(r, p) ⇒ y(p) = 0"},
					Conclusion: "g(r, y) = Σ_{j∈«above»(r, y)} ω(j)",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[A]("r")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					vanishes := b.Assume()
					b.Show(
						"the condition that defines the table holds",
						By(vanishes, defined.At(r, y)))
				}))
			off := a.Have(
				"at every other word the table is 0",
				"∀r:A. ∀y:(num → num). ¬(∀p:num. p < 4 ∧ «loop»(r, p) ⇒ y(p) = 0) ⇒ g(r, y) = 0",
				Derive(func(b *Argument) {
					r := b.FixAs[A]("r")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					fails := b.Assume()
					b.Show(
						"the condition that defines the table fails",
						By(fails, defined.At(r, y)))
				}))
			fibreFinite := a.Have(
				"finitely many full records lie above a record",
				"∀r:A. finite(«fibre»(r))",
				Derive(func(b *Argument) {
					b.FixAs[A]("r")
					b.Show(
						"they are picked out of the finite set Q",
						By(finiteQ, finite_set.FiniteRestrict.At(Q, b.TermAs[Set[D]]("λj:D. ν(j) = r"))))
				}))
			carriers := a.Have(
				"the full records above r that carry a word lie above r",
				"∀r:A. ∀y:(num → num). «above»(r, y) ⊆ «fibre»(r)",
				Derive(func(b *Argument) {
					b.FixAs[A]("r")
					b.FixAs[Fun[Nat, Nat]]("y")
					b.Show(
						"carrying a word is one more condition",
						BySets())
				}))
			doubled := a.Have(
				"a power of 2 at a doubled exponent is a square",
				"∀e:num. 2 ^ (e * (2 * w)) = 2 ^ (e * w) * 2 ^ (e * w)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("e")
					half := b.TermAs[Nat]("e * w")
					halves := b.Have(
						"the exponent is the sum of its two halves",
						"e * (2 * w) = e * w + e * w",
						ByArith())
					b.Show(
						"a power at a sum is the product of the powers",
						By(halves, nat_arith.PowAdd.At(b.TermAs[Nat]("2"), half, half)))
				}))
			size := a.Have(
				"a table is at most the number of full records above its record times the bound on their weights",
				"∀r:A. ∀y:(num → num). r ∈ R ⇒ |g(r, y)| ≤ 2 ^ ((θ(r) + 1) * (2 * w))",
				Derive(func(b *Argument) {
					r := b.FixAs[A]("r")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					inR := b.Assume()
					b.Cases(b.TermAs[Bool]("∀p:num. p < 4 ∧ «loop»(r, p) ⇒ y(p) = 0"))
					b.When(
						"the word vanishes at the self-reversed ports: the table sums the full records carrying it",
						func(c *Argument, vanishes Fact) {
							carrying := c.TermAs[Set[D]]("«above»(r, y)")
							fibre := c.TermAs[Set[D]]("«fibre»(r)")
							sum := c.Have(
								"the table is the sum of their weights",
								"g(r, y) = Σ_{j∈«above»(r, y)} ω(j)",
								By(vanishes, on.At(r, y)))
							each := c.Have(
								"each of them lies above r, so weighs at most 2^((θ(r) + 1)w)",
								"∀j:D. j ∈ «above»(r, y) ⇒ |ω(j)| ≤ int_of_num(2 ^ ((θ(r) + 1) * w))",
								Derive(func(e *Argument) {
									j := e.FixAs[D]("j")
									carries := e.Assume()
									e.Show(
										"its weight is bounded at the heat of its own record, which is r",
										BySets(carries, weightBound.At(j)))
								}))
							number := c.Have(
								"they are finitely many, at most 2^((θ(r) + 1)w)",
								"finite(«above»(r, y)) ∧ card(«above»(r, y)) ≤ 2 ^ ((θ(r) + 1) * w)",
								ByArith(
									carriers.At(r, y),
									fibreFinite.At(r),
									fibreBound.At(r),
									inR,
									finite_set.FiniteSubset.At(carrying, fibre),
									cardinality.CardSubset.At(carrying, fibre)))
							total := c.Have(
								"so their weights sum to at most their number times that bound",
								"|Σ_{j∈«above»(r, y)} ω(j)| ≤ int_of_num(card(«above»(r, y))) * int_of_num(2 ^ ((θ(r) + 1) * w))",
								By(
									each,
									number,
									int_bounds.IntSumAbsBound.At(
										carrying, ω, c.TermAs[Int]("int_of_num(2 ^ ((θ(r) + 1) * w))"))))
							product := c.Have(
								"and their number times the bound is at most the square of the bound",
								"card(«above»(r, y)) * 2 ^ ((θ(r) + 1) * w) ≤ 2 ^ ((θ(r) + 1) * (2 * w))",
								ByArith(doubled.At(c.TermAs[Nat]("θ(r) + 1")), number))
							c.Show(
								"the table is that sum, within the square of the bound",
								ByArith(product, sum, total))
						})
					b.Otherwise(
						"at any other word the table is 0, within every bound",
						func(c *Argument, fails Fact) {
							c.Show(
								"zero is at most a power of 2",
								ByArith(fails, off.At(r, y)))
						})
				}))
			vanish := a.Have(
				"a table vanishes at a word whose label at some "+
					"port is positive and carried there by no full record",
				Statement{
					Binders: "∀r:A. ∀y:(num → num). ∀p L:num.",
					Hypotheses: []string{
						"p < 4",
						"0 < L",
						"L ≤ y(p)",
						"∀j:D. j ∈ Q ∧ ν(j) = r ⇒ ℓ(j, p) < L",
					},
					Conclusion: "g(r, y) = 0",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[A]("r")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					p := b.FixAs[Nat]("p")
					b.FixAs[Nat]("L")
					large := b.Assume()
					b.Cases(b.TermAs[Bool]("∀q:num. q < 4 ∧ «loop»(r, q) ⇒ y(q) = 0"))
					b.When(
						"the word vanishes at the self-reversed ports: no full record above r carries it",
						func(c *Argument, vanishes Fact) {
							none := c.Have(
								"a full record carrying the word would have a label at least L at the port p",
								"∀j:D. j ∈ «above»(r, y) ⇒ ω(j) = 0",
								Derive(func(e *Argument) {
									e.FixAs[D]("j")
									carries := e.Assume()
									e.Cases(e.TermAs[Bool]("«loop»(r, p)"))
									e.When(
										"the port p is not self-reversed, the word being positive there",
										func(f *Argument, selfReversed Fact) {
											f.Show(
												"the word is 0 at a self-reversed port, and at least L at p",
												ByArith(vanishes.At(p), selfReversed, large))
										})
									e.Otherwise(
										"at the port p the record carries the label of the word",
										func(f *Argument, free Fact) {
											label := f.Have(
												"the record lies above r and carries y(p) at p",
												"j ∈ Q ∧ ν(j) = r ∧ ℓ(j, p) = y(p)",
												By(free, carries, large))
											f.Show(
												"its label at p is below L, and the word is at least L there",
												ByArith(label, large))
										})
								}))
							c.Show(
								"the table is the sum over no full record",
								By(none, vanishes, on.At(r, y), int_sum.Vanish.At(c.TermAs[Set[D]]("«above»(r, y)"), ω)))
						})
					b.Otherwise(
						"at any other word the table is 0",
						func(c *Argument, fails Fact) {
							c.Show(
								"the condition that defines the table fails",
								By(fails, off.At(r, y)))
						})
				}))
			hot := a.Have(
				"a table vanishes where a port label reaches 2^((K + 1)·2w), which bounds every label",
				"∀r:A. ∀y:(num → num). ∀p:num. r ∈ R ∧ p < 4 ∧ 2 ^ ((K + 1) * (2 * w)) ≤ y(p) ⇒ g(r, y) = 0",
				Derive(func(b *Argument) {
					r := b.FixAs[A]("r")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					p := b.FixAs[Nat]("p")
					reaches := b.Assume()
					below := b.Have(
						"the bound is positive, and every full record carries a label below it at the port p",
						"0 < 2 ^ ((K + 1) * (2 * w)) ∧ (∀j:D. j ∈ Q ∧ ν(j) = r ⇒ ℓ(j, p) < 2 ^ ((K + 1) * (2 * w)))",
						ByArith(labelled, reaches))
					b.Show(
						"so no full record above r carries the word",
						By(below, reaches, vanish.At(r, y, p, b.TermAs[Nat]("2 ^ ((K + 1) * (2 * w))"))))
				}))
			cold := a.Have(
				"at heat 0 a table vanishes already where a port label reaches 2^(2w)",
				"∀r:A. ∀y:(num → num). ∀p:num. r ∈ R ∧ θ(r) = 0 ∧ p < 4 ∧ 2 ^ (2 * w) ≤ y(p) ⇒ g(r, y) = 0",
				Derive(func(b *Argument) {
					r := b.FixAs[A]("r")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					p := b.FixAs[Nat]("p")
					reaches := b.Assume()
					below := b.Have(
						"the bound is positive, and a full record above r, "+
							"of heat 0, carries a label below it at the port p",
						"0 < 2 ^ (2 * w) ∧ (∀j:D. j ∈ Q ∧ ν(j) = r ⇒ ℓ(j, p) < 2 ^ (2 * w))",
						ByArith(coldLabelled, reaches))
					b.Show(
						"so no full record above r carries the word",
						By(below, reaches, vanish.At(r, y, p, b.TermAs[Nat]("2 ^ (2 * w)"))))
				}))
			states := a.Have(
				"a table has at most as many states as its record has full records above it",
				"∀r:A. r ∈ R ⇒ finite(«states»(g(r))) ∧ card(«states»(g(r))) ≤ 2 ^ ((θ(r) + 1) * w)",
				Derive(func(b *Argument) {
					r := b.FixAs[A]("r")
					inR := b.Assume()
					word, wordDef := b.LetAs[Fun[D, Fun[Nat, Nat]]](
						"word", "λj:D. λi:num. COND(i < 4 ∧ ¬«loop»(r, i), ℓ(j, i), 0)")
					fibre := b.TermAs[Set[D]]("«fibre»(r)")
					tableStates := b.TermAs[Set[Fun[Nat, Nat]]]("«states»(g(r))")
					words := b.TermAs[Set[Fun[Nat, Nat]]]("image(word, «fibre»(r))")
					read := b.Have(
						"every state is the word of a full record above r, "+
							"read as 0 at the self-reversed ports and from port 4 on",
						"«states»(g(r)) ⊆ image(word, «fibre»(r))",
						Simp(Fwd(set_basic.SubsetDef)),
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Nat]]("x")
							state := c.Conjuncts(
								c.Assume(),
								"a state vanishes from port 4 on",
								"the table does not vanish at a state")
							beyond, nonzero := state[0], state[1]
							vanishes := c.Have(
								"so the state vanishes at the self-reversed ports, the table being 0 at any other word",
								"∀p:num. p < 4 ∧ «loop»(r, p) ⇒ x(p) = 0",
								By(Normalized, nonzero, off.At(r, x)))
							j, carries := c.ObtainAs[D](
								"some full record above r carries the state, a sum over none being 0",
								"∃j:D. j ∈ «above»(r, x)",
								By(nonzero, vanishes, on.At(r, x), int_sum.Vanish.At(c.TermAs[Set[D]]("«above»(r, x)"), ω)))
							same := c.Have(
								"the state is the word of that record, port by port",
								"word(j) = x",
								Funext(),
								c.ForEach(func(_ *Expr[Nat]) Action {
									return BySets(wordDef, carries, vanishes, beyond)
								}))
							c.Show(
								"so it is the word of a full record above r",
								By(same, carries, set_image.FunInImage.At(word, fibre, j)))
						}))
					b.Show(
						"the words of finitely many records are finitely many, and no more than the records",
						ByArith(
							read,
							fibreFinite.At(r),
							fibreBound.At(r),
							inR,
							finite_set.FiniteImage.At(word, fibre),
							finite_set.FiniteSubset.At(tableStates, words),
							cardinality.CardSubset.At(tableStates, words),
							cardinality.CardImageLe.At(word, fibre)))
				}))
			a.Show(
				"the table identity, the size, the two vanishing ranges and the states",
				By(on, size, hot, cold, states))
		}),
})}
