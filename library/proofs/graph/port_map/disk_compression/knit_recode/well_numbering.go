package knit_recode

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_reset"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSocket is the type of a socket of a full record: the two halves of the socket of the record
// under it, each beside the label of the port.
type KitSocket = Prod[Prod[B, Nat], Prod[B, Nat]]

// WellKitNumbering — the full records that a round leaves well are numbered into a kit that is
// well as the stage writes it, at the width 16384w, the charge cap (K + 2)·Z and the area 36·N:
// the numbers below card(F) list the full records one-to-one, a number carrying the terminal
// label, the heat, the exponent and the weight of the record it lists, its bit at a terminal and 0
// elsewhere, its charges below d + 4 and 0 from there on, and its sockets coded beside their
// reverses by numbers; and at every input the listing carries the configurations of the kit
// one-to-one onto the configurations of the full records, with the same exponent, charges and
// volume, the weight of a configuration of full records being that of the one configuration of
// numbers listing it. KitNumbering lists the full records and SocketPairCodes codes the sockets of
// the numbers; the coded numbers are still a knit (KnitRecode), and a set of them balances on
// the coded sockets exactly when it does on the sockets (ConfigurationsRecode), a bit being read at
// a terminal only, so the configurations of the kit are the numbered ones. The bounds of a number
// are those of the record it lists, 1000·(θ + 1)·2w being at most (θ + 1)·16384w; the numbers of
// heat at most v are as many as the full records they list (ListedCount); and a sum or a product
// over the records listed by a set of numbers runs over the set, the listing repeating none.
var WellKitNumbering = wellKitNumberingThm{family.Add(registry.ProofEntry{
	Name: "WellKitNumbering",
	Key:  "prop_16df4fc49cb76dea",
	Reading: "Q holds the records of the new deck, with terminal labels t₁ (0 for none), bits β₁, " +
		"heats θ₁, sockets κ₁, tables g₁, exponents e₁ and charges c₁; F holds its full records, and " +
		"the full record q lies over the record π(q), carries the labelling ℓ(q) of its ports and " +
		"weighs g₁(π(q), ℓ(q)). The hypotheses on F are the conclusion of NextWell, «next»(y) being " +
		"the configurations of full records at the input y; the bound on the tables is CatalogRound's, " +
		"and n, positive and at most the old area N, is the number of terminals. ε lists F and ν codes " +
		"the sockets; the kit of the numbers is disk_slab_kit_of at the components «socket», " +
		"«terminal», …, «charge», and «kit»(ε, ν, y) are its configurations at the input y.",
	Build: family.Theorem(Statement{
		Binders: "∀Q:set(A). " +
			"∀n:num. " +
			"∀t₁ β₁ θ₁:(A → num). " +
			"∀κ₁:(A → num → prod(B, B)). " +
			"∀g₁:(A → (num → num) → int). " +
			"∀e₁:(A → int). " +
			"∀c₁:(A → num → int). " +
			"∀F:set(E). " +
			"∀π:(E → A). " +
			"∀ℓ:(E → num → num). " +
			"∀K w Z N d:num.",
		Hypotheses: []string{
			"0 < n",
			"n ≤ N",
			"image(π, F) ⊆ Q",
			"∀r:A. ∀y:(num → num). r ∈ Q ⇒ |g₁(r, y)| ≤ 2 ^ (1000 * (θ₁(r) + 1) * (2 * w))",
			"disk_knit(F, n, λq:E. t₁(π(q)), «full»)",
			"finite(F)",
			"∀q:E. " +
				"    q ∈ F ⇒ " +
				"    t₁(π(q)) ≤ n ∧ " +
				"    (t₁(π(q)) ≠ 0 ⇒ β₁(π(q)) < 2) ∧ " +
				"    θ₁(π(q)) ≤ K ∧ " +
				"    |e₁(π(q))| ≤ &((K + 2) * Z) ∧ " +
				"    (∀k:num. k < d + 4 ⇒ |c₁(π(q), k)| ≤ &((K + 2) * Z))",
			"∀i:num. card({q:E | q ∈ F ∧ θ₁(π(q)) ≤ i}) ≤ 2 ^ ((i + 1) * (16384 * w))",
			"∀y:(num → num). ∀S:set(E). S ∈ «next»(y) ⇒ card(S) ≤ 36 * N",
		},
		Conclusion: "∃ε:(num → E). ∃ν:(prod(prod(B, num), prod(B, num)) → num). " +
			"    bijective_on(«numbers», F, ε) ∧ " +
			"    disk_slab_kit_well(K, " +
			"        n, " +
			"        16384 * w, " +
			"        (K + 2) * Z, " +
			"        36 * N, " +
			"        disk_slab_kit_of(card(F), " +
			"            «socket»(ε, ν), " +
			"            «terminal»(ε), " +
			"            «bit»(ε), " +
			"            «heat»(ε), " +
			"            «exponent»(ε), " +
			"            «weight»(ε), " +
			"            «charge»(ε))) ∧ " +
			"    (∀y:(num → num). " +
			"        finite(«kit»(ε, ν, y)) ∧ " +
			"        bijective_on(«kit»(ε, ν, y), «next»(y), λS:set(num). image(ε, S))) ∧ " +
			"    (∀y:(num → num). ∀S:set(num). " +
			"        S ∈ «kit»(ε, ν, y) ⇒ " +
			"        image(ε, S) ∈ «next»(y) ∧ " +
			"        Σ_{q∈image(ε, S)} e₁(π(q)) = Σ_{j∈S} «exponent»(ε, j) ∧ " +
			"        (∀k:num. k < d + 4 ⇒ Σ_{q∈image(ε, S)} c₁(π(q), k) = Σ_{j∈S} «charge»(ε, j, k)) ∧ " +
			"        (∀v:num. Σ_{q∈image(ε, S)} v ^ θ₁(π(q)) = Σ_{j∈S} v ^ «heat»(ε, j))) ∧ " +
			"    (∀y:(num → num). ∀T:set(E). " +
			"        T ∈ «next»(y) ⇒ " +
			"        Π_{q∈T} g₁(π(q), ℓ(q)) = " +
			"        Σ_{S∈{S:set(num) | S ∈ «kit»(ε, ν, y) ∧ image(ε, S) = T}} Π_{j∈S} «weight»(ε, j))",
		Abbrev: Abbrev{
			{Name: "full", Text: "λq:E. λp:num. socket_label(κ₁(π(q), p), ℓ(q, p))"},
			{Name: "next", Text: "λy:(num → num). " +
				"    disk_configurations(F, n, λq:E. t₁(π(q)), λq:E. β₁(π(q)), «full», y)"},
			{Name: "numbers", Text: "{j:num | j < card(F)}"},
			{Name: "socket", Text: "λε:(num → E). " +
				"λν:(prod(prod(B, num), prod(B, num)) → num). " +
				"λj:num. " +
				"λp:num. " +
				"    (ν(«full»(ε(j), p)), ν(pair_swap(«full»(ε(j), p))))"},
			{Name: "terminal", Text: "λε:(num → E). λj:num. t₁(π(ε(j)))"},
			{Name: "bit", Text: "λε:(num → E). λj:num. COND(t₁(π(ε(j))) = 0, 0, β₁(π(ε(j))))"},
			{Name: "heat", Text: "λε:(num → E). λj:num. θ₁(π(ε(j)))"},
			{Name: "exponent", Text: "λε:(num → E). λj:num. e₁(π(ε(j)))"},
			{Name: "weight", Text: "λε:(num → E). λj:num. g₁(π(ε(j)), ℓ(ε(j)))"},
			{Name: "charge", Text: "λε:(num → E). λj:num. λk:num. " +
				"    COND(k < d + 4, c₁(π(ε(j)), k), int_of_num(0))"},
			{Name: "kit", Text: "λε:(num → E). λν:(prod(prod(B, num), prod(B, num)) → num). λy:(num → num). " +
				"    disk_configurations(«numbers», n, «terminal»(ε), «bit»(ε), «socket»(ε, ν), y)"},
			// The entries below are read by the proof's claims only.
			{Name: "plain", Text: "λε:(num → E). λj:num. λp:num. «full»(ε(j), p)"},
			{Name: "numbered", Text: "λε:(num → E). λy:(num → num). " +
				"    disk_configurations(«numbers», n, «terminal»(ε), λj:num. β₁(π(ε(j))), «plain»(ε), y)"},
			{Name: "sockets", Text: "λε:(num → E). " +
				"    {«full»(ε(j), p) | j:num, p:num | j ∈ «numbers» ∧ p < 4} ∪ " +
				"    {pair_swap(«full»(ε(j), p)) | j:num, p:num | j ∈ «numbers» ∧ p < 4}"},
		},
	},
		func(
			a *Argument,
			Q *Expr[Set[A]],
			n *Expr[Nat],
			t1, β1, θ1 *Arrow[A, Nat],
			κ1 *Arrow2[A, Nat, Prod[B, B]],
			g1 *Arrow2[A, Fun[Nat, Nat], Int],
			e1 *Arrow[A, Int],
			c1 *Arrow2[A, Nat, Int],
			F *Expr[Set[E]],
			π *Arrow[E, A],
			ℓ *Arrow2[E, Nat, Nat],
			K, w, Z, N, d *Expr[Nat],
			positive, withinArea, over, tables, knit, finite, ranged, counted, sized Fact,
		) {
			numbers := a.TermAs[Set[Nat]]("«numbers»")
			count := a.TermAs[Nat]("card(F)")
			ε, listing := a.ObtainAs[Fun[Nat, E]](
				"list the full records by the numbers below their count (KitNumbering)",
				"∃ε:(num → E). "+
					"    bijective_on(«numbers», F, ε) ∧ "+
					"    disk_knit(«numbers», n, «terminal»(ε), «plain»(ε)) ∧ "+
					"    (∀y:(num → num). bijective_on(«numbered»(ε, y), «next»(y), λS:set(num). image(ε, S)))",
				By(
					finite,
					knit,
					KitNumbering.At(
						F,
						n,
						a.TermAs[Fun[E, Nat]]("λq:E. t₁(π(q))"),
						a.TermAs[Fun[E, Nat]]("λq:E. β₁(π(q))"),
						a.TermAs[Fun2[E, Nat, KitSocket]]("«full»"))))
			listed := a.Conjuncts(
				listing,
				"ε lists the full records one-to-one by the numbers below card(F)",
				"the numbers, with the terminal labels and the sockets of the records they list, form a knit",
				"and at every input ε carries the numbered "+
					"configurations one-to-one onto those of the full records")
			listsOnce, numbersKnit, numberedOnto := listed[0], listed[1], listed[2]
			sides := a.Conjuncts(
				a.Simplified(listsOnce, Fwd(functions.BijectiveOnDef)),
				"ε repeats no number below card(F)",
				"and it lists F")
			repeatsNone, listsF := sides[0], sides[1]
			terminal := a.TermAs[Fun[Nat, Nat]]("«terminal»(ε)")
			plain := a.TermAs[Fun2[Nat, Nat, KitSocket]]("«plain»(ε)")
			carry := a.TermAs[Fun[Set[Nat], Set[E]]]("λS:set(num). image(ε, S)")
			ν, coding := a.ObtainAs[Fun[KitSocket, Nat]](
				"code the sockets of the numbers and their reverses one-to-one by numbers (SocketPairCodes)",
				"∃ν:(prod(prod(B, num), prod(B, num)) → num). injective_on(«sockets»(ε), ν)",
				By(
					num_segment.FiniteBelowStrict.At(count),
					set_order.SubsetRefl.At(numbers),
					knit_reset.SocketPairCodes.At(numbers, numbers, plain)))
			inF := a.Have(
				"a number below card(F) lists a full record",
				"∀j:num. j < card(F) ⇒ ε(j) ∈ F",
				BySets(listsF))
			coded := a.Have(
				"the numbers on the coded sockets are still a knit (KnitRecode)",
				"disk_knit(«numbers», n, «terminal»(ε), «socket»(ε, ν))",
				By(numbersKnit, coding, KnitRecode.At(numbers, n, terminal, plain, ν)))
			terminalBit := a.Have(
				"at a terminal the bit of a number is the bit of the record it lists",
				"∀j i:num. «terminal»(ε, j) = i + 1 ⇒ «bit»(ε, j) = β₁(π(ε(j)))",
				ByArith())
			same := a.Have(
				"a set of numbers is a configuration of the kit exactly when it is a numbered configuration",
				"∀y:(num → num). ∀S:set(num). S ∈ «kit»(ε, ν, y) ⇔ S ∈ «numbered»(ε, y)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("y")
					S := b.FixAs[Set[Nat]]("S")
					recoded := b.Have(
						"the coded sockets of a set of numbers balance exactly when its sockets do (ConfigurationsRecode)",
						Statement{
							Hypotheses: []string{
								"S ⊆ «numbers»",
							},
							Conclusion: "disk_balanced(S, «socket»(ε, ν), λj:num. 1) ⇔ disk_balanced(S, «plain»(ε), λj:num. 1)",
						},
						By(coding, ConfigurationsRecode.At(numbers, S, plain, ν)))
					b.Iff()
					b.Forward(
						"a configuration of the kit balances on the sockets, with the bits of the records at its terminals",
						func(h *Argument, configured Fact) {
							inNumbers := h.Have(
								"S is a set of numbers below card(F)",
								"S ⊆ «numbers»",
								BySets(configured))
							balance := h.Have(
								"so its coded sockets balance exactly when its sockets do",
								"disk_balanced(S, «socket»(ε, ν), λj:num. 1) ⇔ disk_balanced(S, «plain»(ε), λj:num. 1)",
								By(recoded, inNumbers))
							h.Show(
								"a configuration reads a bit at a terminal only, where the bits agree",
								BySets(configured, balance, terminalBit))
						})
					b.Backward(
						"a numbered configuration balances on the coded sockets, with its bits at its terminals",
						func(h *Argument, numbered Fact) {
							inNumbers := h.Have(
								"S is a set of numbers below card(F)",
								"S ⊆ «numbers»",
								BySets(numbered))
							balance := h.Have(
								"so its coded sockets balance exactly when its sockets do",
								"disk_balanced(S, «socket»(ε, ν), λj:num. 1) ⇔ disk_balanced(S, «plain»(ε), λj:num. 1)",
								By(recoded, inNumbers))
							h.Show(
								"a configuration reads a bit at a terminal only, where the bits agree",
								BySets(numbered, balance, terminalBit))
						})
				}))
			kitIs := a.Have(
				"so at every input the configurations of the kit are the numbered configurations",
				"∀y:(num → num). «kit»(ε, ν, y) = «numbered»(ε, y)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("y")
					b.Show(
						"two sets with the same members",
						By(
							same,
							set_basic.Extension.At(
								b.TermAs[Set[Set[Nat]]]("«kit»(ε, ν, y)"),
								b.TermAs[Set[Set[Nat]]]("«numbered»(ε, y)"))))
				}))
			thin := a.Have(
				"ε repeats no number of a set of numbers below card(F), and such a set is finite",
				"∀S:set(num). S ⊆ «numbers» ⇒ injective_on(S, ε) ∧ finite(S)",
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Nat]]("S")
					below := b.Assume()
					b.Show(
						"a subset of the finitely many numbers that ε tells apart",
						By(
							repeatsNone,
							below,
							functions.InjectiveOnSubset.At(ε, S, numbers),
							finite_set.FiniteSubset.At(S, numbers),
							num_segment.FiniteBelowStrict.At(count)))
				}))
			intSums := a.Have(
				"so a sum of integers over the records listed by a set of numbers runs over the set",
				"∀S:set(num). ∀f:(E → int). S ⊆ «numbers» ⇒ Σ_{q∈image(ε, S)} f(q) = Σ_{j∈S} f(ε(j))",
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Nat]]("S")
					f := b.FixAs[Fun[E, Int]]("f")
					below := b.Assume()
					b.Show(
						"the image law of a monoidal sum",
						Simp(Fwd(int_sum.IntSumDef)),
						By(
							thin.At(S),
							below,
							int_ring.MonoidalAdd,
							monoidal.Image.At(b.TermAs[Op[Int]]("int_add"), ε, f, S),
							functions.ComposeApply.At(f, ε)))
				}))
			natSums := a.Have(
				"a sum of numbers likewise",
				"∀S:set(num). ∀f:(E → num). S ⊆ «numbers» ⇒ Σ_{q∈image(ε, S)} f(q) = Σ_{j∈S} f(ε(j))",
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Nat]]("S")
					f := b.FixAs[Fun[E, Nat]]("f")
					below := b.Assume()
					b.Show(
						"the image law of a sum",
						By(thin.At(S), below, nat_sum.Image.At(S, ε, f), functions.ComposeApply.At(f, ε)))
				}))
			products := a.Have(
				"and a product of integers",
				"∀S:set(num). ∀f:(E → int). S ⊆ «numbers» ⇒ Π_{q∈image(ε, S)} f(q) = Π_{j∈S} f(ε(j))",
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Nat]]("S")
					f := b.FixAs[Fun[E, Int]]("f")
					below := b.Assume()
					b.Show(
						"the image law of a monoidal product",
						Simp(Fwd(int_product.IntProductDef)),
						By(
							thin.At(S),
							below,
							int_ring.MonoidalMul,
							monoidal.Image.At(b.TermAs[Op[Int]]("int_mul"), ε, f, S),
							functions.ComposeApply.At(f, ε)))
				}))
			inside := a.Have(
				"a configuration of the kit is a set of numbers below card(F)",
				"∀y:(num → num). ∀S:set(num). S ∈ «kit»(ε, ν, y) ⇒ S ⊆ «numbers»",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("y")
					b.FixAs[Set[Nat]]("S")
					configured := b.Assume()
					b.Show(
						"the first clause of a configuration",
						BySets(configured))
				}))
			bijection := a.Have(
				"so at every input ε carries the configurations of "+
					"the kit one-to-one onto those of the full records",
				"∀y:(num → num). "+
					"    injective_on(«kit»(ε, ν, y), λS:set(num). image(ε, S)) ∧ "+
					"    image(λS:set(num). image(ε, S), «kit»(ε, ν, y)) = «next»(y)",
				Simp(Fwd(kitIs)),
				By(numberedOnto, functions.BijectiveOnDef))
			lists := a.Have(
				"a configuration of the kit lists a configuration of the full records",
				"∀y:(num → num). ∀S:set(num). S ∈ «kit»(ε, ν, y) ⇒ image(ε, S) ∈ «next»(y)",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Nat]]("y")
					S := b.FixAs[Set[Nat]]("S")
					configured := b.Assume()
					at := b.Conjuncts(
						bijection.At(y),
						"ε is one-to-one on the configurations of the kit at y",
						"and carries them onto the configurations of the full records")
					ontoNext := at[1]
					b.Do(ontoNext.RwRev())
					b.Show(
						"the records S lists are the image of a configuration",
						By(configured, set_image.FunInImage.At(carry, b.TermAs[Set[Set[Nat]]]("«kit»(ε, ν, y)"), S)))
				}))
			sizes := a.Have(
				"so it has at most 36·N numbers",
				"∀y:(num → num). ∀S:set(num). S ∈ «kit»(ε, ν, y) ⇒ card(S) ≤ 36 * N",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Nat]]("y")
					S := b.FixAs[Set[Nat]]("S")
					configured := b.Assume()
					b.Show(
						"it has the size of the configuration it lists, ε repeating none of its numbers",
						By(
							configured,
							inside.At(y, S),
							lists.At(y, S),
							thin.At(S),
							sized.At(y, b.TermAs[Set[E]]("image(ε, S)")),
							cardinality.CardImageInj.At(ε, S)))
				}))
			bounds := a.Have(
				"a number has the bounds of the record it lists, its bit read "+
					"as 0 off the terminals and its charges as 0 from d + 4 on",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < card(F)",
					},
					Conclusion: "«bit»(ε, j) < 2 ∧ " +
						"«terminal»(ε, j) ≤ n ∧ " +
						"«heat»(ε, j) ≤ K ∧ " +
						"|«exponent»(ε, j)| ≤ &((K + 2) * Z) ∧ " +
						"|«weight»(ε, j)| ≤ &(2 ^ ((«heat»(ε, j) + 1) * (16384 * w))) ∧ " +
						"(∀k:num. |«charge»(ε, j, k)| ≤ &((K + 2) * Z))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					record := b.TermAs[E]("ε(j)")
					listedRecord := b.Have(
						"the number lists a full record, over a record of Q",
						"ε(j) ∈ F ∧ π(ε(j)) ∈ Q",
						BySets(inF.At(j), below, over))
					heavy := b.Have(
						"its weight is an entry of a table, at most 2^(1000·(θ "+
							"+ 1)·2w), and 1000·(θ + 1)·2w is at most (θ + 1)·16384w",
						"|«weight»(ε, j)| ≤ &(2 ^ ((«heat»(ε, j) + 1) * (16384 * w)))",
						ByArith(
							tables.At(b.TermAs[A]("π(ε(j))"), b.TermAs[Fun[Nat, Nat]]("ℓ(ε(j))")),
							listedRecord,
							nat_order.PowTwoMonotone.At(
								b.TermAs[Nat]("1000 * (θ₁(π(ε(j))) + 1) * (2 * w)"),
								b.TermAs[Nat]("(θ₁(π(ε(j))) + 1) * (16384 * w)"))))
					charges := b.Have(
						"its charges are those of the record below d + 4 and 0 from there on",
						"∀k:num. |«charge»(ε, j, k)| ≤ &((K + 2) * Z)",
						ByArith(ranged.At(record), listedRecord))
					b.Show(
						"and the rest are the bounds of the record, a bit off the terminals being 0",
						ByArith(ranged.At(record), listedRecord, heavy, charges))
				}))
			few := a.Have(
				"the numbers of heat at most v are at most 2^((v + 1)·16384w)",
				"∀v:num. card({j:num | j < card(F) ∧ «heat»(ε, j) ≤ v}) ≤ 2 ^ ((v + 1) * (16384 * w))",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					asMany := b.Have(
						"they are as many as the full records of heat at most v, which they list (ListedCount)",
						"card({j:num | j ∈ «numbers» ∧ θ₁(π(ε(j))) ≤ v}) = card({q:E | q ∈ F ∧ θ₁(π(q)) ≤ v})",
						By(
							listsOnce,
							functions.BijectiveOnDef,
							num_segment.FiniteBelowStrict.At(count),
							disk_knit.ListedCount.At(numbers, ε, F, b.TermAs[Fun[E, Bool]]("λq:E. θ₁(π(q)) ≤ v"))))
					b.Show(
						"and those are at most 2^((v + 1)·16384w)",
						BySets(asMany, counted.At(v)))
				}))
			finitely := a.Have(
				"at every input the configurations of the kit are finitely many",
				"∀y:(num → num). finite(«kit»(ε, ν, y))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("y")
					among := b.Have(
						"they are among the sets of numbers below card(F), by their first clause",
						"«kit»(ε, ν, y) ⊆ {t:set(num) | t ⊆ «numbers»}",
						BySets())
					b.Show(
						"which are finitely many",
						By(
							among,
							num_segment.FiniteBelowStrict.At(count),
							finite_set.FinitePowerset.At(numbers),
							finite_set.FiniteSubset.At(
								b.TermAs[Set[Set[Nat]]]("«kit»(ε, ν, y)"),
								b.TermAs[Set[Set[Nat]]]("{t:set(num) | t ⊆ «numbers»}"))))
				}))
			carried := a.Have(
				"the records listed by a configuration of the kit have "+
					"its exponent, its charges below d + 4 and its volume",
				Statement{
					Binders: "∀y:(num → num). ∀S:set(num).",
					Hypotheses: []string{
						"S ∈ «kit»(ε, ν, y)",
					},
					Conclusion: "Σ_{q∈image(ε, S)} e₁(π(q)) = Σ_{j∈S} «exponent»(ε, j) ∧ " +
						"(∀k:num. k < d + 4 ⇒ Σ_{q∈image(ε, S)} c₁(π(q), k) = Σ_{j∈S} «charge»(ε, j, k)) ∧ " +
						"(∀v:num. Σ_{q∈image(ε, S)} v ^ θ₁(π(q)) = Σ_{j∈S} v ^ «heat»(ε, j))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Nat]]("y")
					S := b.FixAs[Set[Nat]]("S")
					configured := b.Assume()
					below := b.Have(
						"S is a set of numbers below card(F)",
						"S ⊆ «numbers»",
						By(configured, inside.At(y, S)))
					b.Show(
						"each sum over the records S lists runs over S",
						SplitConjAll(
							Case(
								"the exponent",
								By(below, intSums.At(S, b.TermAs[Fun[E, Int]]("λq:E. e₁(π(q))")))),
							Case(
								"a charge below d + 4",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("k")
									early := c.Assume()
									read := c.Have(
										"below d + 4 the charge of a number is that of the record it lists",
										"∀j:num. «charge»(ε, j, k) = c₁(π(ε(j)), k)",
										ByArith(early))
									c.Do(Simp(Fwd(read)))
									c.Show(
										"and the sum of those runs over S",
										By(below, intSums.At(S, c.TermAs[Fun[E, Int]]("λq:E. c₁(π(q), k)"))))
								})),
							Case(
								"the volume at any base",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("v")
									c.Show(
										"a sum of numbers over the records S lists",
										By(below, natSums.At(S, c.TermAs[Fun[E, Nat]]("λq:E. v ^ θ₁(π(q))"))))
								}))))
				}))
			weights := a.Have(
				"a configuration of full records weighs what the one configuration of the kit listing it weighs",
				Statement{
					Binders: "∀y:(num → num). ∀T:set(E).",
					Hypotheses: []string{
						"T ∈ «next»(y)",
					},
					Conclusion: "Π_{q∈T} g₁(π(q), ℓ(q)) = " +
						"Σ_{S∈{S:set(num) | S ∈ «kit»(ε, ν, y) ∧ image(ε, S) = T}} Π_{j∈S} «weight»(ε, j)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Nat]]("y")
					T := b.FixAs[Set[E]]("T")
					configured := b.Assume()
					kitAt := b.TermAs[Set[Set[Nat]]]("«kit»(ε, ν, y)")
					at := b.Conjuncts(
						bijection.At(y),
						"ε is one-to-one on the configurations of the kit at y",
						"and carries them onto the configurations of the full records")
					oneToOne, ontoNext := at[0], at[1]
					imaged := b.Have(
						"T is the image of a configuration of the kit",
						"T ∈ image(λS:set(num). image(ε, S), «kit»(ε, ν, y))",
						ontoNext.Rw(),
						By(configured))
					L, listedBy := b.ObtainAs[Set[Nat]](
						"T is listed by a configuration L of the kit",
						"∃L:set(num). T = image(ε, L) ∧ L ∈ «kit»(ε, ν, y)",
						By(imaged, set_basic.InImage.At(carry, kitAt, T)))
					one := b.Conjuncts(
						listedBy,
						"L lists T",
						"and is a configuration of the kit")
					listsT, isConfigured := one[0], one[1]
					apart := b.Have(
						"two configurations of the kit that list the same records are equal",
						"∀S R:set(num). S ∈ «kit»(ε, ν, y) ∧ R ∈ «kit»(ε, ν, y) ∧ image(ε, S) = image(ε, R) ⇒ S = R",
						By(oneToOne, functions.InjectiveOnDef.At(kitAt, carry)))
					only := b.Have(
						"so L is the one configuration of the kit listing T",
						"∀S:set(num). S ∈ «kit»(ε, ν, y) ∧ image(ε, S) = T ⇔ S = L",
						Derive(func(c *Argument) {
							S := c.FixAs[Set[Nat]]("S")
							c.Iff()
							c.Forward(
								"a configuration listing T lists what L lists",
								func(h *Argument, given Fact) {
									h.Show(
										"so it is L",
										By(listsT, isConfigured, given, apart.At(S, L)))
								})
							c.Backward(
								"and L is such a configuration",
								func(h *Argument, equal Fact) {
									h.Do(equal.Rw())
									h.Show(
										"as it was obtained",
										By(listsT, isConfigured))
								})
						}))
					fibre := b.Have(
						"the configurations of the kit listing T are L alone",
						"{S:set(num) | S ∈ «kit»(ε, ν, y) ∧ image(ε, S) = T} = {L}",
						BySets(only))
					b.Do(fibre.Rw())
					b.Do(listsT.Rw())
					b.Show(
						"a sum over one configuration is its term, and the product over the records L lists runs over L",
						By(
							isConfigured,
							inside.At(y, L),
							products.At(L, b.TermAs[Fun[E, Int]]("λq:E. g₁(π(q), ℓ(q))")),
							int_sum.Sing.At(b.TermAs[Fun[Set[Nat], Int]]("λS:set(num). Π_{j∈S} «weight»(ε, j)"), L)))
				}))
			a.Take(ε)
			a.Take(ν)
			a.Show(
				"the numbered kit is well, and its configurations are those of the full records",
				SplitConjAll(
					Case(
						"ε lists the full records one-to-one",
						By(listsOnce, functions.BijectiveOnDef)),
					Case(
						"the kit of the numbers is well at 16384w, (K + 2)·Z and 36·N",
						Unfold(disk_knit.DiskSlabKitWellDef),
						SplitConjAll(
							Case(
								"there is a terminal",
								By(positive)),
							Case(
								"and at most 36·N of them, being at most N",
								ByArith(withinArea)),
							Case(
								"the numbers on the coded sockets form a knit",
								By(coded)),
							Case(
								"a number has the bounds of the record it lists",
								By(bounds)),
							Case(
								"the numbers of heat at most v are at most 2^((v + 1)·16384w)",
								By(few)),
							Case(
								"a configuration of the kit has at most 36·N numbers",
								By(sizes)))),
					Case(
						"at every input the configurations are finitely many, and "+
							"ε carries them one-to-one onto those of the full records",
						By(finitely, bijection, functions.BijectiveOnDef)),
					Case(
						"a configuration lists a configuration with its exponent, its charges and its volume",
						By(lists, carried)),
					Case(
						"and a configuration of full records weighs what the one configuration listing it weighs",
						By(weights))))
		}),
})}
