package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_bundle_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_recode"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabDeckOlds — at one input, the configurations of a kit lie over those of the deck of tiles
// that its full records lie over: when the second projection carries the configurations of full
// records one-to-one onto the configurations of the kit, the kit lies over the configurations of
// the deck on the recoded sockets, each configuration of the kit sent to the tiles of the one
// configuration of full records over it, with the same exponent, charges and volume, the weight of
// a configuration of tiles being the total weight of the configurations of full records above it.
// The tiles stay a knit on the recoded sockets (KnitRecode), where a configuration of full records
// lies one-to-one over a configuration of tiles (ConfigurationsAbove, the balance read through
// FullConfigurationsRecode). Both projections being one-to-one on a configuration of full records,
// every sum over its tiles or over its records runs over the configuration itself, where a full
// record agrees with its tile and with its record; and the configurations of the kit sent to T are
// the records of the configurations of full records above T.
var KitSlabDeckOlds = kitSlabDeckOldsThm{family.Add(registry.ProofEntry{
	Name: "KitSlabDeckOlds",
	Key:  "prop_a39822d74b4476f3",
	Reading: "X is the kit. R₄ holds the tiles, with terminals t₄, bits β₄, heats θ₄, exponents e₄, " +
		"charges c₄ and sockets σ₄, a knit; ν codes the sockets of the tiles and their reverses " +
		"one-to-one and «coded» is the socket of KnitRecode. F₄ holds the full records, pairs of a tile " +
		"and a record of the kit, the tile with the heat, the exponent and the charges below d that the " +
		"kit has at the record; a full record carries the label ℓ₄(q, p) at the port p, its socket the " +
		"socket of its tile beside the label. «upper»(y) are the configurations of full records at the " +
		"input y. The last three hypotheses are the conclusion of ResetRound's refinement at y; the " +
		"weight of a configuration of tiles is the total weight of the configurations of full records " +
		"above it («old above»), each weighing the product of the weights of its records in the kit.",
	Build: family.Theorem(Statement{
		Binders: "∀α K d n:num. " +
			"∀X:disk_slab_kit. " +
			"∀R₄:set(A). " +
			"∀t₄ β₄ θ₄:(A → num). " +
			"∀e₄:(A → int). " +
			"∀c₄:(A → num → int). " +
			"∀σ₄:(A → num → prod(B, B)). " +
			"∀ν:(prod(B, B) → num). " +
			"∀F₄:set(prod(A, num)). " +
			"∀ℓ₄:(prod(A, num) → num → num). " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"disk_knit(R₄, n, t₄, σ₄)",
			"injective_on(«sockets»(R₄), ν)",
			"finite(F₄)",
			"∀q:prod(A, num). " +
				"    q ∈ F₄ ⇒ " +
				"    fst(q) ∈ R₄ ∧ " +
				"    θ₄(fst(q)) = X.heat(snd(q)) ∧ " +
				"    e₄(fst(q)) = X.exponent(snd(q)) ∧ " +
				"    (∀k:num. k < d ⇒ c₄(fst(q), k) = X.charge(snd(q), k))",
			"∀S:set(prod(A, num)). S ∈ «upper»(y) ⇒ injective_on(S, snd)",
			"injective_on(«upper»(y), λS:set(prod(A, num)). image(snd, S))",
			"image(λS:set(prod(A, num)). image(snd, S), «upper»(y)) = «kit configurations»(n, X, y)",
		},
		Conclusion: "∃Φ:(set(num) → set(A)). " +
			"    disk_lies_over(d, " +
			"        disk_configurations(R₄, n, t₄, β₄, «coded», y), " +
			"        e₄, " +
			"        c₄, " +
			"        λT:set(A). Σ_{S∈«old above»(«coded», F₄, ℓ₄, T)} (Π_{q∈S} X.weight(snd(q))), " +
			"        Φ, " +
			"        «kit configurations»(n, X, y), " +
			"        X.exponent, " +
			"        X.charge, " +
			"        X.weight) ∧ " +
			"    (∀S:set(num). " +
			"        S ∈ «kit configurations»(n, X, y) ⇒ " +
			"        Σ_{q∈Φ(S)} «q»(α, K) ^ θ₄(q) ≤ Σ_{j∈S} «q»(α, K) ^ X.heat(j))",
		Abbrev: Abbrev{
			{Name: "old above", Text: "λκ:(A → num → prod(num, num)). " +
				"λF:set(prod(A, num)). " +
				"λℓ:(prod(A, num) → num → num). " +
				"λT:set(A). " +
				"    disk_lifts(F, fst, λj:prod(A, num). λp:num. socket_label(κ(fst(j), p), ℓ(j, p)), T)"},
			{Name: "sockets", Text: "λX:set(A). " +
				"    {σ₄(j, p) | j:A, p:num | j ∈ X ∧ p < 4} ∪ {pair_swap(σ₄(j, p)) | j:A, p:num | j ∈ X ∧ p < 4}"},
			{Name: "coded", Text: "λj:A. λp:num. (ν(σ₄(j, p)), ν(pair_swap(σ₄(j, p))))"},
			{Name: "upper", Text: "λy:(num → num). " +
				"    disk_configurations(F₄, " +
				"        n, " +
				"        λq:prod(A, num). t₄(fst(q)), " +
				"        λq:prod(A, num). β₄(fst(q)), " +
				"        λq:prod(A, num). λp:num. socket_label(σ₄(fst(q), p), ℓ₄(q, p)), " +
				"        y)"},
			{Name: "lifted", Text: "disk_configurations(F₄, " +
				"    n, " +
				"    λq:prod(A, num). t₄(fst(q)), " +
				"    λq:prod(A, num). β₄(fst(q)), " +
				"    λq:prod(A, num). λp:num. socket_label(«coded»(fst(q), p), ℓ₄(q, p)), " +
				"    y)"},
			{Name: "over", Text: "λT:set(A). {S:set(prod(A, num)) | S ∈ «upper»(y) ∧ image(fst, S) = T}"},
		},
	},
		func(
			a *Argument,
			α, K, d, n *Expr[Nat],
			X Term,
			R4 *Expr[Set[A]],
			t4, β4, θ4 *Expr[Fun[A, Nat]],
			e4 *Expr[Fun[A, Int]],
			c4 *Expr[Fun2[A, Nat, Int]],
			σ4 *Expr[Fun2[A, Nat, Prod[B, B]]],
			ν *Expr[Fun[Prod[B, B], Nat]],
			F4 *Expr[Set[Prod[A, Nat]]],
			ℓ4 *Expr[Fun2[Prod[A, Nat], Nat, Nat]],
			y *Expr[Fun[Nat, Nat]],
			knit, coding, finite, profiled, thin, apart, onto Fact,
		) {
			tile := a.TermAs[Fun[Prod[A, Nat], A]]("fst")
			record := a.TermAs[Fun[Prod[A, Nat], Nat]]("snd")
			records := a.TermAs[Fun[Set[Prod[A, Nat]], Set[Nat]]]("λS:set(prod(A, num)). image(snd, S)")
			upper := a.TermAs[Set[Set[Prod[A, Nat]]]]("«upper»(y)")
			kit := a.TermAs[Set[Set[Nat]]]("«kit configurations»(n, X, y)")

			// The full records over the recoded sockets: ConfigurationsAbove, read at the upper
			// configurations.
			recoded := a.Have(
				"the tiles on the recoded sockets are still a knit (KnitRecode)",
				"disk_knit(R₄, n, t₄, «coded»)",
				By(knit, coding, At(knit_recode.KnitRecode, R4, n, t4, σ4, ν)))
			tiled := a.Have(
				"a full record lies over a tile",
				"∀q:prod(A, num). q ∈ F₄ ⇒ fst(q) ∈ R₄",
				By(profiled))
			over := a.Have(
				"so the tiles of the full records are tiles of the deck",
				"image(fst, F₄) ⊆ R₄",
				BySets(tiled))
			above := a.Conjuncts(
				GroupPremises(
					recoded,
					finite,
					over,
					At(disk_bundle_round.ConfigurationsAbove, R4, n, t4, β4, a.Term("«coded»"), F4, tile, ℓ4, y)),
				"a configuration of full records on the recoded sockets lies "+
					"one-to-one over a configuration of tiles (ConfigurationsAbove)",
				"and those over a configuration T of tiles are exactly the sets of «old above»(T)")
			liesOver, fibresAbove := above[0], above[1]
			same := a.Have(
				"a set of full records is a configuration over the "+
					"recoded sockets exactly when it is an upper configuration",
				"∀S:set(prod(A, num)). S ∈ «lifted» ⇔ S ∈ «upper»(y)",
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Prod[A, Nat]]]("S")
					sub := b.Have(
						"a configuration of full records is a set of full records",
						"S ∈ «lifted» ∨ S ∈ «upper»(y) ⇒ S ⊆ F₄",
						BySets())
					balanced := b.Have(
						"its sockets balance on the recoded sockets exactly when "+
							"they balance on the tiles' (FullConfigurationsRecode)",
						Statement{
							Hypotheses: []string{"S ⊆ F₄"},
							Conclusion: "disk_balanced(S, " +
								"    λq:prod(A, num). λp:num. socket_label(«coded»(fst(q), p), ℓ₄(q, p)), " +
								"    λq:prod(A, num). 1) ⇔ " +
								"disk_balanced(S, " +
								"    λq:prod(A, num). λp:num. socket_label(σ₄(fst(q), p), ℓ₄(q, p)), " +
								"    λq:prod(A, num). 1)",
						},
						Derive(func(c *Argument) {
							within := c.Assume()
							c.Show(
								"the labelled sockets are the halves of the socket each beside the label",
								Simp(Fwd(disk_knit.SocketLabelDef)),
								By(
									over,
									coding,
									within,
									At(
										FullConfigurationsRecode,
										R4,
										σ4,
										ν,
										F4,
										tile,
										ℓ4,
										c.TermAs[Fun2[Prod[A, Nat], Nat, Prod[Prod[B, Nat], Prod[B, Nat]]]](
											"λq:prod(A, num). λp:num. ((fst(σ₄(fst(q), p)), ℓ₄(q, p)), (snd(σ₄(fst(q), p)), ℓ₄(q, p)))"),
										S)))
						}))
					b.Show(
						"and the other clauses of the two sets are the same",
						BySets(sub, balanced))
				}))
			agree := a.Have(
				"so the configurations over the recoded sockets are the upper configurations",
				"«lifted» = «upper»(y)",
				By(same, set_basic.Extension.At(a.TermAs[Set[Set[Prod[A, Nat]]]]("«lifted»"), upper)))
			projected := a.Have(
				"an upper configuration lies one-to-one over a configuration of tiles",
				Statement{
					Binders: "∀S:set(prod(A, num)).",
					Hypotheses: []string{
						"S ∈ «upper»(y)",
					},
					Conclusion: "injective_on(S, fst) ∧ image(fst, S) ∈ disk_configurations(R₄, n, t₄, β₄, «coded», y)",
				},
				By(liesOver, same))
			fibres := a.Have(
				"and the upper configurations over a configuration T of tiles are the sets of «old above»(T)",
				Statement{
					Binders: "∀T:set(A).",
					Hypotheses: []string{
						"T ∈ disk_configurations(R₄, n, t₄, β₄, «coded», y)",
					},
					Conclusion: "«over»(T) = «old above»(«coded», F₄, ℓ₄, T)",
				},
				agree.RwRev(),
				By(fibresAbove))
			within := a.Have(
				"an upper configuration is a set of full records",
				"∀S:set(prod(A, num)). S ∈ «upper»(y) ⇒ S ⊆ F₄",
				BySets())
			thinned := a.Have(
				"both projections are one-to-one on an upper configuration, which is finite",
				"∀S:set(prod(A, num)). S ∈ «upper»(y) ⇒ injective_on(S, snd) ∧ injective_on(S, fst) ∧ finite(S)",
				By(finite, thin, within, projected, finite_set.FiniteSubset))

			// Sums and products over the tiles and over the records of an upper configuration run
			// over the configuration.
			intTiles := a.Have(
				"a sum of integers over the tiles of an upper configuration runs over the configuration",
				"∀S:set(prod(A, num)). ∀f:(A → int). S ∈ «upper»(y) ⇒ Σ_{x∈image(fst, S)} f(x) = Σ_{q∈S} f(fst(q))",
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Prod[A, Nat]]]("S")
					f := b.FixAs[Fun[A, Int]]("f")
					member := b.Assume()
					b.Show(
						"the image law of a monoidal sum",
						Simp(Fwd(int_sum.IntSumDef)),
						By(
							thinned.At(S),
							member,
							int_ring.MonoidalAdd,
							monoidal.Image.At(b.TermAs[Op[Int]]("int_add"), tile, f, S),
							functions.ComposeApply.At(f, tile)))
				}))
			intRecords := a.Have(
				"and so does a sum of integers over its records",
				Statement{
					Binders: "∀S:set(prod(A, num)). ∀f:(num → int).",
					Hypotheses: []string{
						"S ∈ «upper»(y)",
					},
					Conclusion: "Σ_{j∈image(snd, S)} f(j) = Σ_{q∈S} f(snd(q))",
				},
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Prod[A, Nat]]]("S")
					f := b.FixAs[Fun[Nat, Int]]("f")
					member := b.Assume()
					b.Show(
						"the image law of a monoidal sum",
						Simp(Fwd(int_sum.IntSumDef)),
						By(
							thinned.At(S),
							member,
							int_ring.MonoidalAdd,
							monoidal.Image.At(b.TermAs[Op[Int]]("int_add"), record, f, S),
							functions.ComposeApply.At(f, record)))
				}))
			natTiles := a.Have(
				"a sum of numbers over its tiles likewise",
				"∀S:set(prod(A, num)). ∀f:(A → num). S ∈ «upper»(y) ⇒ Σ_{x∈image(fst, S)} f(x) = Σ_{q∈S} f(fst(q))",
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Prod[A, Nat]]]("S")
					f := b.FixAs[Fun[A, Nat]]("f")
					member := b.Assume()
					b.Show(
						"the image law of a sum",
						By(thinned.At(S), member, nat_sum.Image.At(S, tile, f), functions.ComposeApply.At(f, tile)))
				}))
			natRecords := a.Have(
				"a sum of numbers over its records",
				Statement{
					Binders: "∀S:set(prod(A, num)). ∀f:(num → num).",
					Hypotheses: []string{
						"S ∈ «upper»(y)",
					},
					Conclusion: "Σ_{j∈image(snd, S)} f(j) = Σ_{q∈S} f(snd(q))",
				},
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Prod[A, Nat]]]("S")
					f := b.FixAs[Fun[Nat, Nat]]("f")
					member := b.Assume()
					b.Show(
						"the image law of a sum",
						By(thinned.At(S), member, nat_sum.Image.At(S, record, f), functions.ComposeApply.At(f, record)))
				}))
			products := a.Have(
				"and a product of integers over its records",
				Statement{
					Binders: "∀S:set(prod(A, num)). ∀f:(num → int).",
					Hypotheses: []string{
						"S ∈ «upper»(y)",
					},
					Conclusion: "Π_{j∈image(snd, S)} f(j) = Π_{q∈S} f(snd(q))",
				},
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Prod[A, Nat]]]("S")
					f := b.FixAs[Fun[Nat, Int]]("f")
					member := b.Assume()
					b.Show(
						"the image law of a monoidal product",
						Simp(Fwd(int_product.IntProductDef)),
						By(
							thinned.At(S),
							member,
							int_ring.MonoidalMul,
							monoidal.Image.At(b.TermAs[Op[Int]]("int_mul"), record, f, S),
							functions.ComposeApply.At(f, record)))
				}))

			// The map: a configuration of the kit is sent to the tiles of the one upper configuration
			// over it.
			_, inverse := a.ObtainAs[Fun[Set[Nat], Set[Prod[A, Nat]]]](
				"the records determine an upper configuration: let h send them back to it",
				"∃h:(set(num) → set(prod(A, num))). ∀S:set(prod(A, num)). S ∈ «upper»(y) ⇒ h(image(snd, S)) = S",
				By(apart, functions.InjectiveOnLeftInverse.At(records, upper)))
			listed := a.Have(
				"a configuration of the kit is the records of an upper configuration",
				Statement{
					Binders: "∀W:set(num).",
					Hypotheses: []string{
						"W ∈ «kit configurations»(n, X, y)",
					},
					Conclusion: "∃L:set(prod(A, num)). W = image(snd, L) ∧ L ∈ «upper»(y)",
				},
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Nat]]("W")
					member := b.Assume()
					b.Show(
						"the second projection carries the upper configurations onto those of the kit",
						By(member, onto, set_basic.InImage.At(records, upper, W)))
				}))
			finitely := a.Have(
				"the kit has finitely many configurations",
				"finite(«kit configurations»(n, X, y))",
				Derive(func(b *Argument) {
					among := b.Have(
						"they are among the sets of records of the kit, by their first clause",
						"«kit configurations»(n, X, y) ⊆ {t:set(num) | t ⊆ {j:num | j < X.size}}",
						BySets())
					b.Show(
						"which are finitely many",
						By(
							among,
							num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("X.size")),
							finite_set.FinitePowerset.At(b.TermAs[Set[Nat]]("{j:num | j < X.size}")),
							finite_set.FiniteSubset.At(
								kit, b.TermAs[Set[Set[Nat]]]("{t:set(num) | t ⊆ {j:num | j < X.size}}"))))
				}))
			carried := a.Have(
				"a configuration of the kit is sent to a configuration of the "+
					"deck with its exponent, its charges below d and its volume",
				Statement{
					Binders: "∀W:set(num).",
					Hypotheses: []string{
						"W ∈ «kit configurations»(n, X, y)",
					},
					Conclusion: "image(fst, h(W)) ∈ disk_configurations(R₄, n, t₄, β₄, «coded», y) ∧ " +
						"Σ_{q∈image(fst, h(W))} e₄(q) = Σ_{j∈W} X.exponent(j) ∧ " +
						"(∀k:num. k < d ⇒ Σ_{q∈image(fst, h(W))} c₄(q, k) = Σ_{j∈W} X.charge(j, k)) ∧ " +
						"Σ_{q∈image(fst, h(W))} «q»(α, K) ^ θ₄(q) = Σ_{j∈W} «q»(α, K) ^ X.heat(j)",
				},
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Nat]]("W")
					member := b.Assume()
					L, lies := b.UnpackAs[Set[Prod[A, Nat]]](GroupPremises(member, listed.At(W)), "L")
					is := b.Conjuncts(
						lies,
						"W is the records of L",
						"and L is an upper configuration")
					recordsOfL, upperL := is[0], is[1]
					b.Do(recordsOfL.Rw())
					back := b.Have(
						"h sends the records of L back to L",
						"h(image(snd, L)) = L",
						By(upperL, inverse.At(L)))
					b.Do(back.Rw())
					inside := b.Have(
						"L is a set of full records",
						"L ⊆ F₄",
						By(upperL, within.At(L)))
					profile := b.Have(
						"a full record of L has the heat, the exponent and the charges below d of its record",
						Statement{
							Binders: "∀q:prod(A, num).",
							Hypotheses: []string{
								"q ∈ L",
							},
							Conclusion: "θ₄(fst(q)) = X.heat(snd(q)) ∧ " +
								"e₄(fst(q)) = X.exponent(snd(q)) ∧ " +
								"(∀k:num. k < d ⇒ c₄(fst(q), k) = X.charge(snd(q), k))",
						},
						BySets(inside, profiled))
					b.Show(
						"each sum over the tiles of L and the sum over its records run over L, where the terms agree",
						SplitConjAll(
							Case(
								"the tiles of L are a configuration of the deck",
								By(upperL, projected.At(L))),
							Case(
								"the exponent",
								By(
									upperL,
									profile,
									intTiles.At(L, e4),
									intRecords.At(L, b.TermAs[Fun[Nat, Int]]("X.exponent")),
									int_sum.Congruence.At(
										L,
										b.TermAs[Fun[Prod[A, Nat], Int]]("λq:prod(A, num). e₄(fst(q))"),
										b.TermAs[Fun[Prod[A, Nat], Int]]("λq:prod(A, num). X.exponent(snd(q))")))),
							Case(
								"a charge below d",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("k")
									early := c.Assume()
									charges := c.Have(
										"the charge of a full record of L is that of its record",
										"∀q:prod(A, num). q ∈ L ⇒ c₄(fst(q), k) = X.charge(snd(q), k)",
										By(early, profile))
									c.Show(
										"so the two sums over L agree",
										By(
											upperL,
											charges,
											intTiles.At(L, c.TermAs[Fun[A, Int]]("λx:A. c₄(x, k)")),
											intRecords.At(L, c.TermAs[Fun[Nat, Int]]("λj:num. X.charge(j, k)")),
											int_sum.Congruence.At(
												L,
												c.TermAs[Fun[Prod[A, Nat], Int]]("λq:prod(A, num). c₄(fst(q), k)"),
												c.TermAs[Fun[Prod[A, Nat], Int]]("λq:prod(A, num). X.charge(snd(q), k)"))))
								})),
							Case(
								"the volume",
								Derive(func(c *Argument) {
									heats := c.Have(
										"a full record of L weighs in the volume what its record weighs",
										"∀q:prod(A, num). q ∈ L ⇒ «q»(α, K) ^ θ₄(fst(q)) = «q»(α, K) ^ X.heat(snd(q))",
										By(profile))
									c.Show(
										"so the two sums over L agree",
										By(
											upperL,
											heats,
											natTiles.At(L, c.TermAs[Fun[A, Nat]]("λx:A. «q»(α, K) ^ θ₄(x)")),
											natRecords.At(L, c.TermAs[Fun[Nat, Nat]]("λj:num. «q»(α, K) ^ X.heat(j)")),
											nat_sum.Congruence.At(
												L,
												c.TermAs[Fun[Prod[A, Nat], Nat]]("λq:prod(A, num). «q»(α, K) ^ θ₄(fst(q))"),
												c.TermAs[Fun[Prod[A, Nat], Nat]]("λq:prod(A, num). «q»(α, K) ^ X.heat(snd(q))"))))
								}))))
				}))
			weights := a.Have(
				"the configurations of full records above a configuration of tiles "+
					"weigh together what the configurations of the kit sent to it weigh",
				Statement{
					Binders: "∀T:set(A).",
					Hypotheses: []string{
						"T ∈ disk_configurations(R₄, n, t₄, β₄, «coded», y)",
					},
					Conclusion: "Σ_{S∈«old above»(«coded», F₄, ℓ₄, T)} (Π_{q∈S} X.weight(snd(q))) = " +
						"Σ_{S∈{S:set(num) | S ∈ «kit configurations»(n, X, y) ∧ image(fst, h(S)) = T}} Π_{j∈S} X.weight(j)",
				},
				Derive(func(b *Argument) {
					T := b.FixAs[Set[A]]("T")
					configured := b.Assume()
					overT := b.TermAs[Set[Set[Prod[A, Nat]]]]("«over»(T)")
					weight := b.TermAs[Fun[Set[Nat], Int]]("λW:set(num). Π_{j∈W} X.weight(j)")
					b.Do(GroupPremises(configured, fibres.At(T)).RwRev())
					sent := b.Have(
						"a configuration of the kit is sent to T exactly when "+
							"it is the records of an upper configuration over T",
						"∀W:set(num). "+
							"    W ∈ «kit configurations»(n, X, y) ∧ image(fst, h(W)) = T ⇔ "+
							"    (∃S:set(prod(A, num)). W = image(snd, S) ∧ S ∈ «upper»(y) ∧ image(fst, S) = T)",
						Derive(func(c *Argument) {
							W := c.FixAs[Set[Nat]]("W")
							c.Iff()
							c.Forward(
								"a configuration of the kit sent to T is the records of an upper configuration, which h returns",
								func(g *Argument, given Fact) {
									sentTo := g.Conjuncts(
										given,
										"W is a configuration of the kit",
										"sent to T")
									configured, toT := sentTo[0], sentTo[1]
									L, lies := g.UnpackAs[Set[Prod[A, Nat]]](GroupPremises(configured, listed.At(W)), "L")
									is := g.Conjuncts(
										lies,
										"W is the records of L",
										"and L is an upper configuration")
									recordsOfL, upperL := is[0], is[1]
									g.Take(L)
									g.Show(
										"so the tiles of L are T",
										By(recordsOfL, upperL, toT, inverse.At(L)))
								})
							c.Backward(
								"the records of an upper configuration over T are "+
									"a configuration of the kit that h sends back to it",
								func(g *Argument, given Fact) {
									S, at := g.UnpackAs[Set[Prod[A, Nat]]](given, "S")
									g.Show(
										"the second projection carries the upper configurations onto those of the kit",
										By(at, inverse.At(S), onto, set_image.FunInImage.At(records, upper, S)))
								})
						}))
					fibre := b.Have(
						"so the configurations of the kit sent to T are the records of the upper configurations over T",
						"{W:set(num) | W ∈ «kit configurations»(n, X, y) ∧ image(fst, h(W)) = T} = "+
							"image(λS:set(prod(A, num)). image(snd, S), «over»(T))",
						BySets(sent))
					b.Do(fibre.Rw())
					among := b.Have(
						"the upper configurations over T are upper configurations",
						"«over»(T) ⊆ «upper»(y)",
						BySets())
					injective := b.Have(
						"which their records tell apart",
						"injective_on(«over»(T), λS:set(prod(A, num)). image(snd, S))",
						By(among, apart, functions.InjectiveOnSubset.At(records, overT, upper)))
					imaged := b.Have(
						"so the sum over the records of the upper configurations over T runs over those configurations",
						"Σ_{W∈image(λS:set(prod(A, num)). image(snd, S), «over»(T))} (Π_{j∈W} X.weight(j)) = "+
							"Σ_{S∈«over»(T)} (Π_{j∈image(snd, S)} X.weight(j))",
						Simp(Fwd(int_sum.IntSumDef)),
						By(
							injective,
							int_ring.MonoidalAdd,
							monoidal.Image.At(b.TermAs[Op[Int]]("int_add"), records, weight, overT),
							functions.ComposeApply.At(weight, records)))
					along := b.Have(
						"and the product over the records of an upper configuration runs over the configuration",
						"∀S:set(prod(A, num)). S ∈ «over»(T) ⇒ Π_{j∈image(snd, S)} X.weight(j) = Π_{q∈S} X.weight(snd(q))",
						BySets(products))
					b.Show(
						"term by term the two sums over the upper configurations over T agree",
						By(
							imaged,
							along,
							int_sum.Congruence.At(
								overT,
								b.TermAs[Fun[Set[Prod[A, Nat]], Int]]("λS:set(prod(A, num)). Π_{j∈image(snd, S)} X.weight(j)"),
								b.TermAs[Fun[Set[Prod[A, Nat]], Int]]("λS:set(prod(A, num)). Π_{q∈S} X.weight(snd(q))"))))
				}))

			a.Take(a.TermAs[Fun[Set[Nat], Set[A]]]("λW:set(num). image(fst, h(W))"))
			a.Show(
				"the kit lies over the deck at y, with its volume",
				Unfold(disk_knit.DiskLiesOverDef),
				SplitConjAll(
					Case(
						"the kit has finitely many configurations",
						By(finitely)),
					Case(
						"a configuration of the kit is sent to a configuration "+
							"of the deck with its exponent and its charges below d",
						By(carried)),
					Case(
						"the configurations of full records above a configuration of "+
							"tiles weigh what the kit's configurations sent to it weigh",
						By(weights)),
					Case(
						"and its volume is the volume of the configuration of the kit",
						Derive(func(b *Argument) {
							W := b.FixAs[Set[Nat]]("W")
							member := b.Assume()
							b.Show(
								"the two volumes are equal",
								ByArith(member, carried.At(W)))
						}))))
		}),
})}
