package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// BundleDeckWeights — a bundle sum over full records is the bundle sum over the records of the
// deck under them at the deck weights: when at every occurrence the records form a knit and
// each full record lies over a record, carrying its sockets labelled and having its exponent and
// its gate charges, the bundle sum of the configurations of full records at the product weights
// equals the bundle sum of the configurations of records, the weight of a configuration T being
// the sum, over the lifts of T, of the product of their weights. At an occurrence a configuration
// of full records lies one-to-one over a configuration of records, and the configurations of full
// records over T are exactly its lifts (ConfigurationsAbove); a sum over the records under a
// configuration runs over the configuration, so the exponent and the charges are kept; so the
// full records lie over the records, and the sum regroups along the projection
// (BundleRegrouping).
var BundleDeckWeights = bundleDeckWeightsThm{family.Add(registry.ProofEntry{
	Name: "BundleDeckWeights",
	Key:  "prop_1a00faa0ef04d341",
	Reading: "J is the set of occurrences of a bundle, b its exterior exponent and G its gate. " +
		"At the occurrence i, R(i) holds the records of the deck, a knit of n(i) terminals with " +
		"terminal labels t (0 for none), bits β, sockets κ, exponents e' and gate charges c', read " +
		"at the input x(i); F(i) holds the full records, and the full record j lies over the record " +
		"π(i, j), carries the label ℓ(i, j, p) at the port p with the socket of π(i, j) labelled by " +
		"it, and has the exponent e(i, j), the charges c(i, j, k) and the weight g(i, j). ω(i, T) is " +
		"the weight of the configuration T of records, as DeckWeight and StubLabelWeight compute it.",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(num). " +
			"∀n:(num → num). " +
			"∀R:(num → set(A)). " +
			"∀t β:(num → A → num). " +
			"∀κ:(num → A → num → prod(B, B)). " +
			"∀e':(num → A → int). " +
			"∀c':(num → A → num → int). " +
			"∀F:(num → set(E)). " +
			"∀π:(num → E → A). " +
			"∀ℓ:(num → E → num → num). " +
			"∀e g:(num → E → int). " +
			"∀c:(num → E → num → int). " +
			"∀x:(num → num → num). " +
			"∀ω:(num → set(A) → int). " +
			"∀G:disk_gate. " +
			"∀b:int.",
		Hypotheses: []string{
			"finite(J)",
			"∀i:num. i ∈ J ⇒ disk_knit(R(i), n(i), t(i), κ(i))",
			"∀i:num. i ∈ J ⇒ finite(F(i)) ∧ image(π(i), F(i)) ⊆ R(i)",
			"∀i:num. ∀j:E. " +
				"    i ∈ J ∧ j ∈ F(i) ⇒ " +
				"    e(i, j) = e'(i, π(i, j)) ∧ (∀k:num. k < G.size ⇒ c(i, j, k) = c'(i, π(i, j), k))",
			"∀i:num. ∀T:set(A). " +
				"    i ∈ J ∧ T ∈ «structural»(i) ⇒ " +
				"    ω(i, T) = Σ_{S∈disk_lifts(F(i), π(i), «sockets»(i), T)} Π_{j∈S} g(i, j)",
		},
		Conclusion: "disk_bundle_sum(J, «full», e, λi:num. λS:set(E). Π_{j∈S} g(i, j), c, G, b) = " +
			"disk_bundle_sum(J, «structural», e', ω, c', G, b)",
		Abbrev: Abbrev{
			{Name: "structural", Text: "λi:num. disk_configurations(R(i), n(i), t(i), β(i), κ(i), x(i))"},
			{Name: "sockets", Text: "λi:num. λj:E. λp:num. socket_label(κ(i, π(i, j), p), ℓ(i, j, p))"},
			{Name: "full", Text: "λi:num. " +
				"    disk_configurations(F(i), " +
				"        n(i), " +
				"        λj:E. t(i, π(i, j)), " +
				"        λj:E. β(i, π(i, j)), " +
				"        «sockets»(i), " +
				"        x(i))"},
		},
	},
		func(
			arg *Argument,
			J *Expr[Set[Nat]],
			n *Arrow[Nat, Nat],
			R *Arrow[Nat, Set[A]],
			t, β *Arrow2[Nat, A, Nat],
			κ *Expr[Fun3[Nat, A, Nat, Prod[B, B]]],
			eʹ *Arrow2[Nat, A, Int],
			cʹ *Expr[Fun3[Nat, A, Nat, Int]],
			F *Arrow[Nat, Set[E]],
			π *Arrow2[Nat, E, A],
			ℓ *Expr[Fun3[Nat, E, Nat, Nat]],
			e, g *Arrow2[Nat, E, Int],
			c *Expr[Fun3[Nat, E, Nat, Int]],
			x *Arrow2[Nat, Nat, Nat],
			ω *Arrow2[Nat, Set[A], Int],
			G *Expr[disk_knit.DiskGate],
			b *Expr[Int],
			finite, knits, records, read, weights Fact,
		) {
			above := arg.Have(
				"at an occurrence the full records lie over the records of a "+
					"knit, so ConfigurationsAbove gives the configurations over one",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ J",
					},
					Conclusion: "(∀S:set(E). " +
						"    S ∈ «full»(i) ⇒ injective_on(S, π(i)) ∧ image(π(i), S) ∈ «structural»(i)) ∧ " +
						"(∀T:set(A). " +
						"    T ∈ «structural»(i) ⇒ " +
						"    {S:set(E) | S ∈ «full»(i) ∧ image(π(i), S) = T} = disk_lifts(F(i), π(i), «sockets»(i), T))",
				},
				Derive(func(sub *Argument) {
					i := sub.FixAs[Nat]("i")
					occurs := sub.Assume()
					sub.Show(
						"the knit, the full records and the input of the occurrence",
						By(
							knits.At(i),
							records.At(i),
							occurs,
							At(
								ConfigurationsAbove,
								sub.TermAs[Set[A]]("R(i)"),
								sub.TermAs[Nat]("n(i)"),
								sub.TermAs[Fun[A, Nat]]("t(i)"),
								sub.TermAs[Fun[A, Nat]]("β(i)"),
								sub.TermAs[Fun2[A, Nat, Prod[B, B]]]("κ(i)"),
								sub.TermAs[Set[E]]("F(i)"),
								sub.TermAs[Fun[E, A]]("π(i)"),
								sub.TermAs[Fun2[E, Nat, Nat]]("ℓ(i)"),
								sub.TermAs[Fun[Nat, Nat]]("x(i)"))))
				}))
			projects := arg.Have(
				"a configuration of full records lies one-to-one over a configuration of records",
				Statement{
					Binders: "∀i:num. ∀S:set(E).",
					Hypotheses: []string{
						"i ∈ J",
						"S ∈ «full»(i)",
					},
					Conclusion: "injective_on(S, π(i)) ∧ image(π(i), S) ∈ «structural»(i)",
				},
				Derive(func(sub *Argument) {
					i := sub.FixAs[Nat]("i")
					S := sub.FixAs[Set[E]]("S")
					given := sub.Conjuncts(
						sub.Assume(),
						"i is an occurrence",
						"S is a configuration of full records there")
					occurs, configured := given[0], given[1]
					claims := sub.Conjuncts(
						GroupPremises(occurs, above.At(i)),
						"a configuration of full records of the occurrence lies one-to-one over one of records",
						"and the configurations over a configuration T are its lifts")
					liesOver := claims[0]
					sub.Show(
						"the first claim at S",
						By(liesOver.At(S), configured))
				}))
			fibreWeights := arg.Have(
				"the weight of a configuration T of records is the "+
					"sum over the configurations of full records over T",
				Statement{
					Binders: "∀i:num. ∀T:set(A).",
					Hypotheses: []string{
						"i ∈ J",
						"T ∈ «structural»(i)",
					},
					Conclusion: "ω(i, T) = Σ_{S∈{S:set(E) | S ∈ «full»(i) ∧ image(π(i), S) = T}} Π_{j∈S} g(i, j)",
				},
				Derive(func(sub *Argument) {
					i := sub.FixAs[Nat]("i")
					T := sub.FixAs[Set[A]]("T")
					given := sub.Conjuncts(
						sub.Assume(),
						"i is an occurrence",
						"T is a configuration of records there")
					occurs, configured := given[0], given[1]
					claims := sub.Conjuncts(
						GroupPremises(occurs, above.At(i)),
						"a configuration of full records of the occurrence lies one-to-one over one of records",
						"and the configurations over a configuration T are its lifts")
					fibresAbove := claims[1]
					sub.Show(
						"these configurations are the sets the weight sums over",
						By(fibresAbove.At(T), configured, weights.At(i, T), occurs))
				}))
			subsets := arg.Have(
				"a configuration of full records is a set of full records",
				"∀i:num. «full»(i) ⊆ {S:set(E) | S ⊆ F(i)}",
				Unfold(disk_knit.DiskConfigurationsDef),
				BySets())
			finitely := arg.Have(
				"so an occurrence has finitely many of them",
				"∀i:num. i ∈ J ⇒ finite(«full»(i))",
				By(subsets, records, finite_set.FinitePowerset, finite_set.FiniteSubset))
			kept := arg.Have(
				"the records under a configuration of full records form "+
					"a configuration with its exponent and its gate charges",
				Statement{
					Binders: "∀i:num. ∀S:set(E).",
					Hypotheses: []string{
						"i ∈ J",
						"S ∈ «full»(i)",
					},
					Conclusion: "image(π(i), S) ∈ «structural»(i) ∧ " +
						"Σ_{q∈image(π(i), S)} e'(i, q) = Σ_{j∈S} e(i, j) ∧ " +
						"(∀k:num. k < G.size ⇒ Σ_{q∈image(π(i), S)} c'(i, q, k) = Σ_{j∈S} c(i, j, k))",
				},
				Derive(func(sub *Argument) {
					i := sub.FixAs[Nat]("i")
					S := sub.FixAs[Set[E]]("S")
					given := sub.Conjuncts(
						sub.Assume(),
						"i is an occurrence",
						"S is a configuration of full records there")
					occurs, configured := given[0], given[1]
					lies := sub.Have(
						"S lies one-to-one over a configuration of records",
						"injective_on(S, π(i)) ∧ image(π(i), S) ∈ «structural»(i)",
						By(projects.At(i, S), occurs, configured))
					pointwise := sub.Have(
						"a full record of S has the exponent and the gate charges of the record under it",
						"∀j:E. j ∈ S ⇒ e(i, j) = e'(i, π(i, j)) ∧ (∀k:num. k < G.size ⇒ c(i, j, k) = c'(i, π(i, j), k))",
						BySets(read, configured, occurs))
					under := sub.TermAs[Fun[E, A]]("π(i)")
					imageSum := sub.Have(
						"the projection is one-to-one on S, so a sum over the records under S runs over S",
						"∀f:(A → int). Σ_{q∈image(π(i), S)} f(q) = Σ_{j∈S} f(π(i, j))",
						Derive(func(inner *Argument) {
							f := inner.FixAs[Fun[A, Int]]("f")
							inner.Show(
								"the image law of a monoidal sum",
								Simp(Fwd(int_sum.IntSumDef)),
								By(
									lies,
									int_ring.MonoidalAdd,
									monoidal.Image.At(inner.TermAs[Op[Int]]("int_add"), under, f, S),
									functions.ComposeApply.At(f, under)))
						}))
					sub.Show(
						"the image is a configuration with the exponent and the gate charges of S",
						SplitConjAll(
							Case(
								"the image is a configuration of records",
								By(lies)),
							Case(
								"its exponent is that of S",
								By(
									imageSum.At(sub.TermAs[Fun[A, Int]]("λq:A. e'(i, q)")),
									pointwise,
									int_sum.Congruence.At(
										S,
										sub.TermAs[Fun[E, Int]]("λj:E. e'(i, π(i, j))"),
										sub.TermAs[Fun[E, Int]]("λj:E. e(i, j)")))),
							Case(
								"and so is each gate charge",
								Derive(func(inner *Argument) {
									inner.FixAs[Nat]("k")
									below := inner.Assume()
									inner.Show(
										"the charge k",
										By(
											imageSum.At(inner.TermAs[Fun[A, Int]]("λq:A. c'(i, q, k)")),
											pointwise,
											below,
											int_sum.Congruence.At(
												S,
												inner.TermAs[Fun[E, Int]]("λj:E. c'(i, π(i, j), k)"),
												inner.TermAs[Fun[E, Int]]("λj:E. c(i, j, k)"))))
								}))))
				}))
			lies := arg.Have(
				"so at an occurrence the configurations of full "+
					"records lie over those of records along the projection",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ J",
					},
					Conclusion: "disk_lies_over(G.size, " +
						"    «structural»(i), " +
						"    e'(i), " +
						"    c'(i), " +
						"    ω(i), " +
						"    λS:set(E). image(π(i), S), " +
						"    «full»(i), " +
						"    e(i), " +
						"    c(i), " +
						"    g(i))",
				},
				Unfold(disk_knit.DiskLiesOverDef),
				By(finitely, kept, fibreWeights))
			arg.Show(
				"the sum regroups along the projection (BundleRegrouping)",
				By(
					finite,
					lies,
					At(
						BundleRegrouping,
						J,
						arg.TermAs[Fun[Nat, Set[Set[E]]]]("«full»"),
						arg.TermAs[Fun[Nat, Set[Set[A]]]]("«structural»"),
						arg.TermAs[Fun2[Nat, Set[E], Set[A]]]("λi:num. λS:set(E). image(π(i), S)"),
						e,
						g,
						c,
						eʹ,
						cʹ,
						ω,
						G,
						b)))
		}),
})}
