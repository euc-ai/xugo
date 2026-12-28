package initial_kit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchKnit — a batch of slabs has an initial kit for each slab, chosen as functions of the slab:
// a knit of at most (K + s(q))(2^w + 2)^4 records with bits, terminal labels and weights in
// bound, whose configurations at any word of bits take at most K + s(q) records, such that at
// occurrences a of slabs of the batch reading bits x, every tuple of
// configurations, one for each occurrence, takes at most K + s(a(i)) records at occurrence i, and
// the tuples weigh the product of the values F(a(i), x(i)). Each slab has a kit (SlabKnit), and a
// choice of one for each slab is the kit of the batch; the sum over the tuples of a product
// multiplies out to the product over the occurrences of the sums over their configurations
// (IndexedProductsSum), and each of these is the value of its slab.
var BatchKnit = batchKnitThm{family.Add(registry.ProofEntry{
	Name: "BatchKnit",
	Key:  "prop_525fe1f5a91d684a",
	Build: family.Theorem(Statement{
		Binders: "∀K w:num. ∀I:set(num). ∀s:(num → num). ∀F:(num → (num → num) → int).",
		Hypotheses: []string{
			"disk_batch(K, w, I, s, F)",
		},
		Conclusion: "∃r:(num → num). " +
			"∃t β:(num → num → num). " +
			"∃κ:(num → num → num → prod(prod(prod(num, num), num), prod(prod(num, num), num))). " +
			"∃g:(num → num → int). " +
			"    (∀q:num. " +
			"        q ∈ I ⇒ " +
			"        disk_knit({j:num | j < r(q)}, s(q), t(q), κ(q)) ∧ " +
			"        r(q) ≤ (K + s(q)) * (2 ^ w + 2) ^ 4 ∧ " +
			"        (∀j:num. j < r(q) ⇒ β(q, j) < 2 ∧ t(q, j) ≤ s(q) ∧ |g(q, j)| ≤ int_of_num(2 ^ w)) ∧ " +
			"        (∀y:(num → num). ∀S:set(num). " +
			"            (∀k:num. k < s(q) ⇒ y(k) < 2) ∧ " +
			"            S ∈ disk_configurations({j:num | j < r(q)}, s(q), t(q), β(q), κ(q), y) ⇒ " +
			"            card(S) ≤ K + s(q))) ∧ " +
			"    (∀J:set(num). ∀a:(num → num). ∀x:(num → num → num). " +
			"        finite(J) ∧ image(a, J) ⊆ I ∧ (∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2) ⇒ " +
			"        (∀C:(num → set(num)). " +
			"            C ∈ «tuples»(r, κ, t, β, J, a, x) ⇒ (∀i:num. i ∈ J ⇒ card(C(i)) ≤ K + s(a(i)))) ∧ " +
			"        Σ_{C∈«tuples»(r, κ, t, β, J, a, x)} real_of_int(Π_{i∈J} Π_{j∈C(i)} g(a(i), j)) = " +
			"        Π_{i∈J} real_of_int(F(a(i), x(i))))",
		Abbrev: Abbrev{
			{Name: "tuples", Text: "λr:(num → num). " +
				"λκ:(num → num → num → prod(prod(prod(num, num), num), prod(prod(num, num), num))). " +
				"λt:(num → num → num). " +
				"λβ:(num → num → num). " +
				"λJ:set(num). " +
				"λa:(num → num). " +
				"λx:(num → num → num). " +
				"    indexed_functions(J, " +
				"        λi:num. ∅, " +
				"        λi:num. " +
				"            disk_configurations({j:num | j < r(a(i))}, " +
				"                s(a(i)), " +
				"                t(a(i)), " +
				"                β(a(i)), " +
				"                κ(a(i)), " +
				"                x(i)))"},
			// Read by the proof alone: the kit of a slab q, and the configurations of an occurrence i
			// over the chosen kits (r, t, β, κ, g), the slabs a and the bits x.
			{Name: "kit", Text: "λr:(num → num). " +
				"λt:(num → num → num). " +
				"λβ:(num → num → num). " +
				"λκ:(num → num → num → prod(prod(prod(num, num), num), prod(prod(num, num), num))). " +
				"λg:(num → num → int). " +
				"λq:num. " +
				"    disk_knit({j:num | j < r(q)}, s(q), t(q), κ(q)) ∧ " +
				"    r(q) ≤ (K + s(q)) * (2 ^ w + 2) ^ 4 ∧ " +
				"    (∀j:num. j < r(q) ⇒ β(q, j) < 2 ∧ t(q, j) ≤ s(q) ∧ |g(q, j)| ≤ int_of_num(2 ^ w)) ∧ " +
				"    (∀y:(num → num). " +
				"        (∀k:num. k < s(q) ⇒ y(k) < 2) ⇒ " +
				"        (∀S:set(num). " +
				"            S ∈ disk_configurations({j:num | j < r(q)}, s(q), t(q), β(q), κ(q), y) ⇒ " +
				"            card(S) ≤ K + s(q)) ∧ " +
				"        Σ_{S∈disk_configurations({j:num | j < r(q)}, s(q), t(q), β(q), κ(q), y)} (Π_{j∈S} g(q, j)) = " +
				"        F(q, y))"},
			{Name: "occurrence configurations", Text: "λi:num. " +
				"    disk_configurations({j:num | j < r(a(i))}, " +
				"        s(a(i)), " +
				"        t(a(i)), " +
				"        β(a(i)), " +
				"        κ(a(i)), " +
				"        λk:num. x(i, k))"},
		},
	},
		func(
			a *Argument,
			K, w *Expr[Nat],
			I *Expr[Set[Nat]],
			s *Arrow[Nat, Nat],
			F *Arrow2[Nat, Fun[Nat, Nat], Int],
			batch Fact,
		) {
			slabs := a.Conjuncts(
				a.Unfolded(batch, disk_knit.DiskBatchDef),
				"I is finite",
				"and each of its members is a slab")
			each := a.Have(
				"each slab of the batch has an initial kit (SlabKnit)",
				Statement{
					Binders: "∀q:num.",
					Hypotheses: []string{
						"q ∈ I",
					},
					Conclusion: "∃r:num. " +
						"∃t β:(num → num). " +
						"∃κ:(num → num → prod(prod(prod(num, num), num), prod(prod(num, num), num))). " +
						"∃g:(num → int). " +
						"    disk_knit({j:num | j < r}, s(q), t, κ) ∧ " +
						"    r ≤ (K + s(q)) * (2 ^ w + 2) ^ 4 ∧ " +
						"    (∀j:num. j < r ⇒ β(j) < 2 ∧ t(j) ≤ s(q) ∧ |g(j)| ≤ int_of_num(2 ^ w)) ∧ " +
						"    (∀y:(num → num). " +
						"        (∀k:num. k < s(q) ⇒ y(k) < 2) ⇒ " +
						"        (∀S:set(num). " +
						"            S ∈ disk_configurations({j:num | j < r}, s(q), t, β, κ, y) ⇒ card(S) ≤ K + s(q)) ∧ " +
						"        Σ_{S∈disk_configurations({j:num | j < r}, s(q), t, β, κ, y)} (Π_{j∈S} g(j)) = F(q, y))",
				},
				Derive(func(b *Argument) {
					q := b.FixAs[Nat]("q")
					inI := b.Assume()
					b.Show(
						"a member of the batch is a slab",
						By(slabs[1].At(q), inI, At(SlabKnit, K, s.Apply(q), w, b.TermAs[Fun[Fun[Nat, Nat], Int]]("F(q)"))))
				}))
			r, t, β, κ, g, kits := a.Obtain5As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], Fun2[Nat, Nat, Nat], Fun3[Nat, Nat, Nat, Prod[Prod[Prod[Nat, Nat], Nat], Prod[Prod[Nat, Nat], Nat]]], Fun2[Nat, Nat, Int]](
				"choose a kit for each slab",
				"∃r:(num → num). "+
					"∃t β:(num → num → num). "+
					"∃κ:(num → num → num → prod(prod(prod(num, num), num), prod(prod(num, num), num))). "+
					"∃g:(num → num → int). "+
					"∀q:num. "+
					"    q ∈ I ⇒ «kit»(r, t, β, κ, g, q)",
				By(each))
			a.Take(r)
			a.Take(t)
			a.Take(β)
			a.Take(κ)
			a.Take(g)
			a.Show(
				"the chosen kits are the kit of the batch",
				SplitConj(
					Case(
						"each chosen kit is a knit with its bounds, its configurations of at most K + s(q) records",
						Derive(func(b *Argument) {
							q := b.FixAs[Nat]("q")
							inI := b.Assume()
							kit := b.Conjuncts(
								GroupPremises(inI, kits.At(q)),
								"the records of q form a knit",
								"they are at most (K + s(q))(2^w + 2)^4",
								"with their bits, terminal labels and weights in bound",
								"and their configurations weigh the slab's value")
							b.Show(
								"read off the kit",
								By(kit[0], kit[1], kit[2], kit[3]))
						})),
					Case(
						"at occurrences of slabs reading bits, the tuples "+
							"of configurations weigh the product of the values",
						Derive(func(b *Argument) {
							J := b.FixAs[Set[Nat]]("J")
							b.FixAs[Fun[Nat, Nat]]("a")
							b.FixAs[Fun2[Nat, Nat, Nat]]("x")
							given := b.Conjuncts(
								b.Assume(),
								"J is finite",
								"its occurrences read slabs of the batch",
								"and x reads bits at their terminals")
							occurrence := b.Have(
								"occurrence i reads its slab's kit at the word x(i)",
								Statement{
									Binders: "∀i:num.",
									Hypotheses: []string{
										"i ∈ J",
									},
									Conclusion: "(∀S:set(num). S ∈ «occurrence configurations»(i) ⇒ card(S) ≤ K + s(a(i))) ∧ " +
										"Σ_{S∈«occurrence configurations»(i)} (Π_{j∈S} g(a(i), j)) = F(a(i), x(i))",
								},
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
									inJ := c.Assume()
									slab := c.Have(
										"its slab is a member of the batch",
										"a(i) ∈ I",
										BySets(given[1], inJ))
									kit := c.Conjuncts(
										GroupPremises(slab, kits.At(c.TermAs[Nat]("a(i)"))),
										"its records form a knit",
										"they are at most (K + s(a(i)))(2^w + 2)^4",
										"with their bits, terminal labels and weights in bound",
										"and their configurations weigh the slab's value")
									bits := c.Have(
										"x(i) reads bits at the terminals of the slab",
										"∀k:num. k < s(a(i)) ⇒ x(i, k) < 2",
										By(given[2], inJ))
									c.Show(
										"its configurations at x(i)",
										By(kit[3].At(c.TermAs[Fun[Nat, Nat]]("λk:num. x(i, k)")), bits))
								}))
							finitely := b.Have(
								"an occurrence has finitely many configurations",
								"∀i:num. i ∈ J ⇒ finite(«occurrence configurations»(i))",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
									c.Assume()
									records := c.TermAs[Set[Nat]]("{j:num | j < r(a(i))}")
									within := c.Have(
										"its configurations are sets of its records",
										"«occurrence configurations»(i) ⊆ {S:set(num) | S ⊆ {j:num | j < r(a(i))}}",
										BySets())
									c.Show(
										"of which there are finitely many",
										By(
											within,
											At(finite_set.FiniteSubset, c.TermAs[Set[Set[Nat]]]("«occurrence configurations»(i)")),
											finite_set.FinitePowerset.At(records),
											num_segment.FiniteBelowStrict))
								}))
							values := b.Have(
								"the configurations of occurrence i weigh the value of its slab, in ℝ",
								Statement{
									Binders: "∀i:num.",
									Hypotheses: []string{
										"i ∈ J",
									},
									Conclusion: "Σ_{S∈«occurrence configurations»(i)} real_of_int(Π_{j∈S} g(a(i), j)) = " +
										"real_of_int(F(a(i), x(i)))",
								},
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									inJ := c.Assume()
									c.Show(
										"a sum of integers read in ℝ",
										By(
											finitely.At(i),
											inJ,
											occurrence.At(i),
											real_int.IntSumBridge.At(
												c.TermAs[Set[Set[Nat]]]("«occurrence configurations»(i)"),
												c.TermAs[Fun[Set[Nat], Int]]("λS:set(num). Π_{j∈S} g(a(i), j)"))))
								}))
							configurations := b.TermAs[Fun[Nat, Set[Set[Nat]]]]("«occurrence configurations»")
							b.Show(
								"a tuple of configurations has its records in bound, and the tuples multiply out",
								SplitConj(
									Case(
										"the configuration at occurrence i has at most K + s(a(i)) records",
										Derive(func(c *Argument) {
											C := c.FixAs[Fun[Nat, Set[Nat]]]("C")
											tuple := c.Assume()
											i := c.FixAs[Nat]("i")
											inJ := c.Assume()
											coordinate := c.Have(
												"its coordinate at i is a configuration of the occurrence",
												"C(i) ∈ «occurrence configurations»(i)",
												By(
													tuple,
													inJ,
													indexed_functions.IndexedFunctionsCoordinate.At(
														J,
														c.TermAs[Fun[Nat, Set[Nat]]]("λi:num. ∅"),
														configurations,
														i,
														C)))
											c.Show(
												"which is in bound",
												By(occurrence.At(i), inJ, coordinate))
										})),
									Case(
										"the tuples weigh the product of the slab values",
										CalcEq(
											Leg(
												b.TermAs[Real](
													"Σ_{C∈indexed_functions(J, λi:num. ∅, «occurrence configurations»)} (Π_{i∈J} real_of_int(Π_{j∈C(i)} g(a(i), j)))"),
												"an integer product read in ℝ is the product of its factors",
												By(given[0], real_sum.CongruenceEverywhere, real_int_product.IntProductBridge)),
											Leg(
												b.TermAs[Real]("Π_{i∈J} Σ_{S∈«occurrence configurations»(i)} real_of_int(Π_{j∈S} g(a(i), j))"),
												"a sum over the tuples of a product is the product of the sums (IndexedProductsSum)",
												By(
													given[0],
													finitely,
													real_product.IndexedProductsSum.At(
														J,
														configurations,
														b.TermAs[Fun[Nat, Set[Nat]]]("λi:num. ∅"),
														b.TermAs[Fun2[Nat, Set[Nat], Real]](
															"λi:num. λS:set(num). real_of_int(Π_{j∈S} g(a(i), j))")))),
											FinalLeg(
												"each occurrence weighs the value of its slab",
												By(values, real_product.Congruence))))))
						}))))
		}),
})}
