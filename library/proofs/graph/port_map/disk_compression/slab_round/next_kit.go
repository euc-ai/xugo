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
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// slabFull is the type of a full record: a record with the labels of its ports.
type slabFull = Prod[A, Fun[Nat, Nat]]

// KitOverRecords — the numbered kit of the full records lies over the records: when the full
// records over a knit of records are well for a round, as NextWell leaves them, they are
// numbered into a kit that is well at the width 16384w, the cap (K + 2)·Z and the area 36·N, and
// at every input the kit lies over the configurations of records, each of its configurations
// sent to one with its exponent, its charges and its volume, the weight of a configuration of
// records being the total weight of the configurations of full records above it.
// WellKitNumbering lists the full records by the numbers below their count and gives the kit,
// well as written, its configurations carried one-to-one onto those of the full records. A
// configuration of full records lies one-to-one over a configuration of records, and those over
// a configuration T are the sets of «above»(T) (ConfigurationsAbove); so a configuration of the
// kit is sent to the records under the full records it lists, a sum over those records runs
// over the full records and then over the configuration, and the configurations of the kit sent
// to T correspond one to one to the sets of «above»(T), each with the weight of the set it lists.
var KitOverRecords = kitOverRecordsThm{family.Add(registry.ProofEntry{
	Name: "KitOverRecords",
	Key:  "prop_4be15165060f5272",
	Reading: "Q holds the records, a knit with terminal labels t₁ (0 for none), bits β₁, heats " +
		"θ₁, sockets κ₁, tables g₁, exponents e₁ and charges c₁. F holds the full records: the full " +
		"record q lies over the record fst(q), carries the labels snd(q), the socket «socket»(q, p) " +
		"at the port p and the weight g₁(fst(q), snd(q)); «next»(y) are the configurations of full " +
		"records at the input y, and «above»(T) the sets of full records lying one above each " +
		"record of T with balanced sockets. The new kit X₃ lies over the configurations of records " +
		"through Ψ; a is the base of the volume. In the proof ε lists the full records and ν codes " +
		"their sockets: «coded», «terminal», «bit», «heat», «exponent», «weight» and «charge» are " +
		"the kit's fields at them, «numbered»(ε, ν) the kit, «kit»(ε, ν, y) its configurations at y " +
		"and «under»(ε, S) the records under the full records S lists.",
	Build: family.Theorem(Statement{
		Binders: "∀Q:set(A). " +
			"∀n:num. " +
			"∀t₁ β₁ θ₁:(A → num). " +
			"∀κ₁:(A → num → prod(B, B)). " +
			"∀g₁:(A → (num → num) → int). " +
			"∀e₁:(A → int). " +
			"∀c₁:(A → num → int). " +
			"∀F:set(prod(A, num → num)). " +
			"∀K w Z N d a:num.",
		Hypotheses: []string{
			"0 < n",
			"n ≤ N",
			"image(fst, F) ⊆ Q",
			"disk_knit(Q, n, t₁, κ₁)",
			"∀r:A. ∀y:(num → num). r ∈ Q ⇒ |g₁(r, y)| ≤ 2 ^ (1000 * (θ₁(r) + 1) * (2 * w))",
			"disk_knit(F, n, λq:prod(A, num → num). t₁(fst(q)), «socket»)",
			"finite(F)",
			"∀q:prod(A, num → num). " +
				"    q ∈ F ⇒ " +
				"    t₁(fst(q)) ≤ n ∧ " +
				"    (t₁(fst(q)) ≠ 0 ⇒ β₁(fst(q)) < 2) ∧ " +
				"    θ₁(fst(q)) ≤ K ∧ " +
				"    |e₁(fst(q))| ≤ &((K + 2) * Z) ∧ " +
				"    (∀k:num. k < d + 4 ⇒ |c₁(fst(q), k)| ≤ &((K + 2) * Z))",
			"∀i:num. card({q:prod(A, num → num) | q ∈ F ∧ θ₁(fst(q)) ≤ i}) ≤ 2 ^ ((i + 1) * (16384 * w))",
			"∀y:(num → num). ∀S:set(prod(A, num → num)). S ∈ «next»(y) ⇒ card(S) ≤ 36 * N",
		},
		Conclusion: "∃X₃:disk_slab_kit. " +
			"    disk_slab_kit_well(K, n, 16384 * w, (K + 2) * Z, 36 * N, X₃) ∧ " +
			"    (∀y:(num → num). ∃Ψ:(set(num) → set(A)). " +
			"        disk_lies_over(d + 4, " +
			"            disk_configurations(Q, n, t₁, β₁, κ₁, y), " +
			"            e₁, " +
			"            c₁, " +
			"            λT:set(A). Σ_{S∈«above»(T)} (Π_{q∈S} g₁(fst(q), snd(q))), " +
			"            Ψ, " +
			"            «kit configurations»(n, X₃, y), " +
			"            X₃.exponent, " +
			"            X₃.charge, " +
			"            X₃.weight) ∧ " +
			"        (∀S:set(num). " +
			"            S ∈ «kit configurations»(n, X₃, y) ⇒ Σ_{j∈S} a ^ X₃.heat(j) ≤ Σ_{q∈Ψ(S)} a ^ θ₁(q)))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λq:prod(A, num → num). λp:num. socket_label(κ₁(fst(q), p), snd(q)(p))"},
			{Name: "next", Text: "λy:(num → num). " +
				"    disk_configurations(F, " +
				"        n, " +
				"        λq:prod(A, num → num). t₁(fst(q)), " +
				"        λq:prod(A, num → num). β₁(fst(q)), " +
				"        «socket», " +
				"        y)"},
			{Name: "above", Text: "λT:set(A). disk_lifts(F, fst, «socket», T)"},
			{Name: "coded", Text: "λε:(num → prod(A, num → num)). " +
				"λν:(prod(prod(B, num), prod(B, num)) → num). " +
				"λj:num. " +
				"λp:num. " +
				"    (ν(«socket»(ε(j), p)), ν(pair_swap(«socket»(ε(j), p))))"},
			{Name: "terminal", Text: "λε:(num → prod(A, num → num)). λj:num. t₁(fst(ε(j)))"},
			{Name: "bit", Text: "λε:(num → prod(A, num → num)). λj:num. " +
				"    COND(t₁(fst(ε(j))) = 0, 0, β₁(fst(ε(j))))"},
			{Name: "heat", Text: "λε:(num → prod(A, num → num)). λj:num. θ₁(fst(ε(j)))"},
			{Name: "exponent", Text: "λε:(num → prod(A, num → num)). λj:num. e₁(fst(ε(j)))"},
			{Name: "weight", Text: "λε:(num → prod(A, num → num)). λj:num. g₁(fst(ε(j)), snd(ε(j)))"},
			{Name: "charge", Text: "λε:(num → prod(A, num → num)). λj:num. λk:num. " +
				"    COND(k < d + 4, c₁(fst(ε(j)), k), int_of_num(0))"},
			{Name: "numbered", Text: "λε:(num → prod(A, num → num)). " +
				"λν:(prod(prod(B, num), prod(B, num)) → num). " +
				"    disk_slab_kit_of(card(F), " +
				"        «coded»(ε, ν), " +
				"        «terminal»(ε), " +
				"        «bit»(ε), " +
				"        «heat»(ε), " +
				"        «exponent»(ε), " +
				"        «weight»(ε), " +
				"        «charge»(ε))"},
			{Name: "kit", Text: "λε:(num → prod(A, num → num)). " +
				"λν:(prod(prod(B, num), prod(B, num)) → num). " +
				"λy:(num → num). " +
				"    disk_configurations({j:num | j < card(F)}, n, «terminal»(ε), «bit»(ε), «coded»(ε, ν), y)"},
			{Name: "under", Text: "λε:(num → prod(A, num → num)). λS:set(num). image(fst, image(ε, S))"},
		},
	},
		func(
			arg *Argument,
			Q *Expr[Set[A]],
			n *Expr[Nat],
			t1, β1, θ1 *Arrow[A, Nat],
			κ1 *Arrow2[A, Nat, Prod[B, B]],
			g1 *Arrow2[A, Fun[Nat, Nat], Int],
			e1 *Arrow[A, Int],
			c1 *Arrow2[A, Nat, Int],
			F *Expr[Set[slabFull]],
			K, w, Z, N, d, a *Expr[Nat],
			positive, withinArea, over, knit, tables, fullKnit, finite, ranged, counted, sized Fact,
		) {
			first := arg.TermAs[Fun[slabFull, A]]("fst")
			labels := arg.TermAs[Fun2[slabFull, Nat, Nat]]("snd")
			ε, _, numbered := arg.Unpack2As[Fun[Nat, slabFull], Fun[knit_recode.KitSocket, Nat]](
				GroupPremises(
					positive,
					withinArea,
					over,
					tables,
					fullKnit,
					finite,
					ranged,
					counted,
					sized,
					At(
						knit_recode.WellKitNumbering, Q, n, t1, β1, θ1, κ1, g1, e1, c1, F, first, labels, K, w, Z, N, d)),
				"ε", "ν")
			kit := arg.Conjuncts(
				numbered,
				"ε lists the full records one-to-one by the numbers below card(F)",
				"the numbers with the data of the full records they list are a well kit",
				"at every input the configurations of the kit are finitely many, "+
					"and ε carries them one-to-one onto those of the full records",
				"a configuration lists a configuration with its exponent, its charges and its volume",
				"a configuration of full records weighs what the configurations listing it weigh")
			listing, kitWell, carriedOnto, listsWith := kit[0], kit[1], kit[2], kit[3]
			repeatsNone := arg.Have(
				"ε repeats no number below card(F)",
				"injective_on({j:num | j < card(F)}, ε)",
				By(listing, functions.BijectiveOnDef))
			intImage := arg.Have(
				"a sum of integers over the records under a set of "+
					"full records, no two over one record, runs over the set",
				Statement{
					Binders: "∀I:set(prod(A, num → num)). ∀f:(A → int).",
					Hypotheses: []string{
						"injective_on(I, fst)",
					},
					Conclusion: "Σ_{q∈image(fst, I)} f(q) = Σ_{j∈I} f(fst(j))",
				},
				Derive(func(b *Argument) {
					I := b.FixAs[Set[slabFull]]("I")
					f := b.FixAs[Fun[A, Int]]("f")
					apart := b.Assume()
					b.Show(
						"the image law of a monoidal sum",
						Simp(Fwd(int_sum.IntSumDef)),
						By(
							Normalized,
							apart,
							int_ring.MonoidalAdd,
							monoidal.Image.At(b.TermAs[Op[Int]]("int_add"), first, f, I),
							functions.ComposeApply.At(f, first)))
				}))
			natImage := arg.Have(
				"a sum of numbers likewise",
				Statement{
					Binders: "∀I:set(prod(A, num → num)). ∀f:(A → num).",
					Hypotheses: []string{
						"injective_on(I, fst)",
					},
					Conclusion: "Σ_{q∈image(fst, I)} f(q) = Σ_{j∈I} f(fst(j))",
				},
				Derive(func(b *Argument) {
					I := b.FixAs[Set[slabFull]]("I")
					f := b.FixAs[Fun[A, Nat]]("f")
					apart := b.Assume()
					b.Show(
						"the image law of a sum",
						By(Normalized, apart, nat_sum.Image.At(I, first, f), functions.ComposeApply.At(f, first)))
				}))
			lying := arg.Have(
				"at every input a configuration of the kit is sent to the records "+
					"under the full records it lists, and so the kit lies over the records",
				"∀y:(num → num). "+
					"    disk_lies_over(d + 4, "+
					"        disk_configurations(Q, n, t₁, β₁, κ₁, y), "+
					"        e₁, "+
					"        c₁, "+
					"        λT:set(A). Σ_{S∈«above»(T)} Π_{q∈S} g₁(fst(q), snd(q)), "+
					"        «under»(ε), "+
					"        «kit»(ε, ν, y), "+
					"        «exponent»(ε), "+
					"        «charge»(ε), "+
					"        «weight»(ε)) ∧ "+
					"    (∀S:set(num). S ∈ «kit»(ε, ν, y) ⇒ Σ_{j∈S} a ^ «heat»(ε, j) ≤ Σ_{q∈«under»(ε, S)} a ^ θ₁(q))",
				Derive(func(c *Argument) {
					y := c.FixAs[Fun[Nat, Nat]]("y")
					kitAt := c.TermAs[Set[Set[Nat]]]("«kit»(ε, ν, y)")
					carry := c.TermAs[Fun[Set[Nat], Set[slabFull]]]("λS:set(num). image(ε, S)")
					above := c.Conjuncts(
						c.Have(
							"a configuration of full records lies one-to-one over one of records, "+
								"and those over T are the sets of «above»(T) (ConfigurationsAbove)",
							"(∀S:set(prod(A, num → num)). "+
								"    S ∈ «next»(y) ⇒ "+
								"    injective_on(S, fst) ∧ image(fst, S) ∈ disk_configurations(Q, n, t₁, β₁, κ₁, y)) ∧ "+
								"(∀T:set(A). "+
								"    T ∈ disk_configurations(Q, n, t₁, β₁, κ₁, y) ⇒ "+
								"    {S:set(prod(A, num → num)) | S ∈ «next»(y) ∧ image(fst, S) = T} = «above»(T))",
							By(
								knit,
								finite,
								over,
								At(disk_bundle_round.ConfigurationsAbove, Q, n, t1, β1, κ1, F, first, labels, y))),
						"a configuration of full records lies one-to-one over a configuration of records",
						"the configurations of full records over T are the sets of «above»(T)")
					liesOver, fibresAbove := above[0], above[1]
					at := c.Conjuncts(
						carriedOnto.At(y),
						"the configurations of the kit at y are finitely many",
						"and ε carries them one-to-one onto the configurations of the full records")
					finitelyMany := at[0]
					carried := c.Conjuncts(
						c.Have(
							"ε is one-to-one on them and carries them onto the configurations of the full records",
							"injective_on(«kit»(ε, ν, y), λS:set(num). image(ε, S)) ∧ "+
								"image(λS:set(num). image(ε, S), «kit»(ε, ν, y)) = «next»(y)",
							By(at[1], functions.BijectiveOnDef)),
						"ε is one-to-one on them",
						"and carries them onto the configurations of the full records")
					toldApart, ontoNext := carried[0], carried[1]
					listed := c.Have(
						"a configuration of the kit lists a configuration of full records",
						"∀S:set(num). S ∈ «kit»(ε, ν, y) ⇒ image(ε, S) ∈ «next»(y)",
						Derive(func(e *Argument) {
							S := e.FixAs[Set[Nat]]("S")
							configured := e.Assume()
							e.Show(
								"as the numbering lists",
								By(configured, listsWith.At(y, S)))
						}))
					projected := c.Have(
						"which lies one-to-one over the records under it, a configuration of records",
						Statement{
							Binders: "∀S:set(num).",
							Hypotheses: []string{
								"S ∈ «kit»(ε, ν, y)",
							},
							Conclusion: "injective_on(image(ε, S), fst) ∧ " +
								"«under»(ε, S) ∈ disk_configurations(Q, n, t₁, β₁, κ₁, y)",
						},
						Derive(func(e *Argument) {
							S := e.FixAs[Set[Nat]]("S")
							configured := e.Assume()
							listedIn := e.Have(
								"S lists a configuration of full records",
								"image(ε, S) ∈ «next»(y)",
								By(configured, listed.At(S)))
							e.Show(
								"and such a configuration lies one-to-one over a configuration of records",
								By(listedIn, liesOver.At(e.TermAs[Set[slabFull]]("image(ε, S)"))))
						}))
					c.Show(
						"through the listing the kit lies over the records with its sums and its weights",
						Unfold(disk_knit.DiskLiesOverDef),
						SplitConjAll(
							Case(
								"the configurations of the kit are finitely many",
								By(finitelyMany)),
							Case(
								"a configuration S is sent to a configuration of records with its exponent and its charges",
								Derive(func(e *Argument) {
									S := e.FixAs[Set[Nat]]("S")
									configured := e.Assume()
									records := e.TermAs[Set[slabFull]]("image(ε, S)")
									sums := e.Conjuncts(
										GroupPremises(configured, listsWith.At(y, S)),
										"S lists a configuration of full records",
										"with its exponent",
										"its charges below d + 4",
										"and its volume at any base")
									sameExponent, sameCharges := sums[1], sums[2]
									lies := e.Conjuncts(
										GroupPremises(configured, projected.At(S)),
										"no two of the full records S lists lie over one record",
										"and the records under them form a configuration")
									oneOverEach, configuredUnder := lies[0], lies[1]
									e.Show(
										"a sum over the records under the full records S lists runs over those full records",
										SplitConjAll(
											Case(
												"the records under them form a configuration",
												By(configuredUnder)),
											Case(
												"the exponent",
												By(oneOverEach, sameExponent, intImage.At(records, e1))),
											Case(
												"a charge below d + 4",
												Derive(func(f *Argument) {
													k := f.FixAs[Nat]("k")
													early := f.Assume()
													f.Show(
														"the charge k over the records, then over the full records",
														By(
															oneOverEach,
															early,
															sameCharges.At(k),
															intImage.At(records, f.TermAs[Fun[A, Int]]("λq:A. c₁(q, k)"))))
												}))))
								})),
							Case(
								"the configurations of full records above T weigh what the configurations sent to T weigh",
								Derive(func(e *Argument) {
									T := e.FixAs[Set[A]]("T")
									structural := e.Assume()
									fibre := e.Have(
										"the sets of «above»(T) are the configurations of full records over T",
										"«above»(T) = {S:set(prod(A, num → num)) | S ∈ «next»(y) ∧ image(fst, S) = T}",
										By(structural, fibresAbove.At(T)))
									thin := e.Have(
										"ε repeats no number of a configuration of the kit",
										"∀S:set(num). S ∈ «kit»(ε, ν, y) ⇒ injective_on(S, ε)",
										Derive(func(f *Argument) {
											S := f.FixAs[Set[Nat]]("S")
											configured := f.Assume()
											below := f.Have(
												"S is a set of numbers below card(F), by the first clause of a configuration",
												"S ⊆ {j:num | j < card(F)}",
												By(configured))
											f.Show(
												"on which ε repeats nothing",
												By(
													repeatsNone,
													below,
													functions.InjectiveOnSubset.At(ε, S, f.TermAs[Set[Nat]]("{j:num | j < card(F)}"))))
										}))
									products := e.Have(
										"so the product of the weights of the full records S lists runs over S",
										"∀S:set(num). S ∈ «kit»(ε, ν, y) ⇒ Π_{q∈image(ε, S)} g₁(fst(q), snd(q)) = Π_{j∈S} «weight»(ε, j)",
										Derive(func(f *Argument) {
											S := f.FixAs[Set[Nat]]("S")
											configured := f.Assume()
											weight := f.TermAs[Fun[slabFull, Int]]("λq:prod(A, num → num). g₁(fst(q), snd(q))")
											f.Show(
												"the image law of a monoidal product",
												Simp(Fwd(int_product.IntProductDef)),
												By(
													GroupPremises(configured, thin.At(S)),
													int_ring.MonoidalMul,
													monoidal.Image.At(f.TermAs[Op[Int]]("int_mul"), ε, weight, S),
													functions.ComposeApply.At(weight, ε)))
										}))
									sent := e.Have(
										"a configuration of the kit sent to T lists a set of «above»(T) of its weight",
										Statement{
											Binders: "∀S:set(num).",
											Hypotheses: []string{
												"S ∈ «kit»(ε, ν, y) ∧ «under»(ε, S) = T",
											},
											Conclusion: "image(ε, S) ∈ «above»(T) ∧ " +
												"Π_{q∈image(ε, S)} g₁(fst(q), snd(q)) = Π_{j∈S} «weight»(ε, j)",
										},
										Derive(func(f *Argument) {
											S := f.FixAs[Set[Nat]]("S")
											given := f.Assume()
											f.Show(
												"it lists a configuration of full records over T, with its weight",
												SplitConj(
													Case(
														"the full records S lists form a configuration, and the records under them are T",
														Derive(func(h *Argument) {
															listedIn := h.Have(
																"S lists a configuration of full records",
																"image(ε, S) ∈ «next»(y)",
																By(given, listed.At(S)))
															h.Do(fibre.Rw())
															h.Show(
																"over T",
																By(listedIn, given))
														})),
													Case(
														"and their weights multiply to the weight of S",
														By(given, products.At(S)))))
										}))
									apart := e.Have(
										"two configurations of the kit that list the same full records are equal",
										"∀S R:set(num). S ∈ «kit»(ε, ν, y) ∧ R ∈ «kit»(ε, ν, y) ∧ image(ε, S) = image(ε, R) ⇒ S = R",
										By(toldApart, functions.InjectiveOnDef.At(kitAt, carry)))
									unique := e.Have(
										"and a set of «above»(T) is listed by exactly one configuration of the kit sent to T",
										Statement{
											Binders: "∀V:set(prod(A, num → num)).",
											Hypotheses: []string{
												"V ∈ «above»(T)",
											},
											Conclusion: "∃!S:set(num). (S ∈ «kit»(ε, ν, y) ∧ «under»(ε, S) = T) ∧ image(ε, S) = V",
										},
										Derive(func(f *Argument) {
											V := f.FixAs[Set[slabFull]]("V")
											aboveT := f.Assume()
											f.Do(fibre.Rw())
											overT := f.Conjuncts(
												aboveT,
												"V is a configuration of full records",
												"and the records under it are T")
											configuredV, underV := overT[0], overT[1]
											imaged := f.Have(
												"V is the image of a configuration of the kit",
												"V ∈ image(λS:set(num). image(ε, S), «kit»(ε, ν, y))",
												By(configuredV, ontoNext))
											L, listedBy := f.ObtainAs[Set[Nat]](
												"V is listed by a configuration L of the kit",
												"∃L:set(num). V = image(ε, L) ∧ L ∈ «kit»(ε, ν, y)",
												By(imaged, set_basic.InImage.At(carry, kitAt, V)))
											one := f.Conjuncts(
												listedBy,
												"L lists V",
												"and is a configuration of the kit")
											listsV, configuredL := one[0], one[1]
											f.Take(L)
											f.Show(
												"L is sent to T, and a configuration of the kit listing V lists what L lists",
												By(listsV, configuredL, underV, apart))
										}))
									e.Show(
										"so the two sums correspond term by term along the listing (monoidal.ReindexGeneral)",
										Simp(Fwd(int_sum.IntSumDef)),
										By(
											unique,
											sent,
											int_ring.MonoidalAdd,
											monoidal.ReindexGeneral.At(
												e.TermAs[Op[Int]]("int_add"),
												e.TermAs[Set[Set[Nat]]]("{S:set(num) | S ∈ «kit»(ε, ν, y) ∧ «under»(ε, S) = T}"),
												e.TermAs[Set[Set[slabFull]]]("«above»(T)"),
												e.TermAs[Fun[Set[Nat], Int]]("λS:set(num). Π_{j∈S} «weight»(ε, j)"),
												e.TermAs[Fun[Set[slabFull], Int]](
													"λS:set(prod(A, num → num)). Π_{q∈S} g₁(fst(q), snd(q))"),
												carry)))
								})),
							Case(
								"with its volume",
								Derive(func(e *Argument) {
									S := e.FixAs[Set[Nat]]("S")
									configured := e.Assume()
									records := e.TermAs[Set[slabFull]]("image(ε, S)")
									sums := e.Conjuncts(
										GroupPremises(configured, listsWith.At(y, S)),
										"S lists a configuration of full records",
										"with its exponent",
										"its charges below d + 4",
										"and its volume at any base")
									sameVolume := sums[3]
									lies := e.Conjuncts(
										GroupPremises(configured, projected.At(S)),
										"no two of the full records S lists lie over one record",
										"and the records under them form a configuration")
									oneOverEach := lies[0]
									e.Show(
										"the volume of S is that of the full records it lists, which is that of the records under them",
										ByArith(
											oneOverEach,
											sameVolume.At(a),
											natImage.At(records, e.TermAs[Fun[A, Nat]]("λq:A. a ^ θ₁(q)"))))
								}))))
				}))
			arg.Take(arg.Term("«numbered»(ε, ν)"))
			arg.Show(
				"the numbers below card(F), each with the data of the full record it lists, are the kit",
				SplitConj(
					Case(
						"the kit is well at 16384w, (K + 2)·Z and 36·N",
						By(kitWell)),
					Case(
						"at an input y it lies over the records through the records under the full records listed",
						Derive(func(c *Argument) {
							y := c.FixAs[Fun[Nat, Nat]]("y")
							c.Take(c.TermAs[Fun[Set[Nat], Set[A]]]("«under»(ε)"))
							c.Show(
								"as shown at every input",
								By(lying.At(y)))
						}))))
		}),
})}
