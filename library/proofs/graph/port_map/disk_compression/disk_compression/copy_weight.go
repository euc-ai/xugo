package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CopyWeight — the weight of a configuration through its copies: in a knit on numbered
// records let finitely many copies lie over the records, each carrying the sockets of its record
// paired with a label, the label 0 wherever its record has four distinct sockets, and let the
// weight of each record of a configuration T be the sum of the weights of its copies. Then the
// sum, over the sets of copies that lie one above each record of T and whose sockets balance, of
// the product of their weights is the product of the weights of the records of T. Such sets are
// the images of the choices of a copy above each record (LiftSections). Placed on its own numbers
// T is joined by a port map σ, and the image of a choice balances exactly when its labels agree
// along σ (LiftBalance); they do, being 0, as every record of T has four distinct sockets
// (ConfigurationSocketsDistinct). So the sum runs over all the choices, and multiplies out into
// the product over T of the sums of the weights of the copies of each record
// (int_bounds.IntIndexedProductsSum).
var CopyWeight = copyWeightThm{family.Add(registry.ProofEntry{
	Name: "CopyWeight",
	Key:  "prop_e19829f214080cd9",
	Reading: "R holds the records of a knit of n terminals with terminal labels t (0 for none) and " +
		"sockets κ, and g(q) is the weight of the record q. F holds the copies: the copy j lies over the " +
		"record π(j), weighs γ(j), and carries at the port p the label ℓ(j, p) and the socket χ(j, p). T " +
		"is a configuration of records but for the bits it exposes, and disk_lifts(F, π, χ, T) holds the " +
		"sets of copies that lie one above each record of T and whose sockets balance. Nothing is asked " +
		"of the copies of a record whose sockets are not distinct: such a record lies in no configuration.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(num). " +
			"∀n:num. " +
			"∀t:(num → num). " +
			"∀κ:(num → num → prod(B, B)). " +
			"∀F:set(E). " +
			"∀π:(E → num). " +
			"∀ℓ:(E → num → num). " +
			"∀χ:(E → num → prod(prod(B, num), prod(B, num))). " +
			"∀γ:(E → int). " +
			"∀g:(num → int). " +
			"∀T:set(num).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(F)",
			"∀j:E. ∀p:num. j ∈ F ∧ p < 4 ⇒ χ(j, p) = socket_label(κ(π(j), p), ℓ(j, p))",
			"∀j:E. ∀p:num. j ∈ F ∧ p < 4 ∧ injective_on({q:num | q < 4}, κ(π(j))) ⇒ ℓ(j, p) = 0",
			"finite(T)",
			"T ⊆ R",
			"disk_balanced(T, κ, λq:num. 1)",
			"card({q:num | q ∈ T ∧ t(q) = 1}) = 1",
			"∀q:num. q ∈ T ⇒ Σ_{j∈{j:E | j ∈ F ∧ π(j) = q}} γ(j) = g(q)",
		},
		Conclusion: "Σ_{S∈disk_lifts(F, π, χ, T)} Π_{j∈S} γ(j) = Π_{q∈T} g(q)",
		Abbrev: Abbrev{
			{Name: "paired", Text: "λj:E. λp:num. socket_label(κ(π(j), p), ℓ(j, p))"},
			{Name: "choices", Text: "indexed_functions(T, " +
				"    λv:num. εj:E. j ∈ F, " +
				"    λv:num. {j:E | j ∈ F ∧ π(j) = v})"},
			{Name: "balancing", Text: "{H:num → E | H ∈ «choices» ∧ disk_balanced(image(H, T), χ, λj:E. 1)}"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[Nat]],
			n *Expr[Nat],
			t *Arrow[Nat, Nat],
			κ *Arrow2[Nat, Nat, Prod[B, B]],
			F *Expr[Set[E]],
			π *Arrow[E, Nat],
			ℓ *Arrow2[E, Nat, Nat],
			χ *Arrow2[E, Nat, Prod[Prod[B, Nat], Prod[B, Nat]]],
			γ *Arrow[E, Int],
			g *Arrow[Nat, Int],
			T *Expr[Set[Nat]],
			knit, finiteF, paired, distinctBare, finiteT, inside, balanced, oneRoot, fibres Fact,
		) {
			itself := a.TermAs[Fun[Nat, Nat]]("λv:num. v")
			somewhere := a.TermAs[Fun[Nat, E]]("λv:num. εj:E. j ∈ F")
			oneToOneItself := a.Have(
				"placed on its own numbers, T is listed one-to-one",
				"injective_on(T, λv:num. v)",
				BySets(functions.InjectiveOnDef.At(T, itself)))
			imageItself := a.Have(
				"onto itself",
				"image(λv:num. v, T) = T",
				BySets())
			listed := a.Have(
				"so the listing of T is a bijection onto T",
				"bijective_on(T, T, λv:num. v)",
				By(oneToOneItself, imageItself, functions.BijectiveOnDef.At(T, T, itself)))
			lifts := a.Have(
				"the lifts of T lie one-to-one over the image of its listing",
				"disk_lifts(F, π, χ, T) = "+
					"{S:set(E) | S ⊆ F ∧ bijective_on(S, image(λv:num. v, T), π) ∧ disk_balanced(S, χ, λj:E. 1)}",
				imageItself.Rw(),
				Cite(disk_knit.DiskLiftsDef, F, π, χ, T))
			σ, joins := a.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"the balanced sockets of T are joined by a port map σ on T",
				"∃σ:(prod(num, num) → prod(num, num)). port_map_on(T, σ) ∧ sockets_joined(T, σ, λv:num. v, κ)",
				By(finiteT, balanced, listed, At(disk_knit.ListedPortMap, T, itself, κ, T)))
			wired := a.Conjuncts(
				joins,
				"σ is a port map on T",
				"joining each dart to one with the reversed socket")
			portMap, joined := wired[0], wired[1]
			oneToOne := a.Have(
				"the knit makes the sockets of T one-to-one on its darts",
				"injective_on(port_darts(T), λd:prod(num, num). κ(fst(d), snd(d)))",
				By(
					knit,
					finiteT,
					inside,
					balanced,
					oneRoot,
					At(disk_knit.ConfigurationSocketsOneToOne, R, T, n, t, κ)))
			bare := a.Have(
				"a record of T has four distinct sockets, so its copies carry the label 0",
				"∀j:E. ∀p:num. j ∈ F ∧ π(j) ∈ T ∧ p < 4 ⇒ ℓ(j, p) = 0",
				Derive(func(b *Argument) {
					j := b.FixAs[E]("j")
					p := b.FixAs[Nat]("p")
					over := b.Assume()
					b.Show(
						"the record under j carries four distinct sockets",
						By(
							over,
							distinctBare.At(j, p),
							knit,
							finiteT,
							inside,
							balanced,
							oneRoot,
							At(disk_knit.ConfigurationSocketsDistinct, R, T, n, t, κ, b.TermAs[Nat]("π(j)"))))
				}))
			sums := a.Have(
				"counted over a set of copies, once each, the sockets are the paired sockets",
				Statement{
					Binders: "∀S:set(E). ∀k:prod(prod(B, num), prod(B, num)).",
					Hypotheses: []string{
						"S ⊆ F",
					},
					Conclusion: "Σ_{j∈S} 1 * card({p:num | p < 4 ∧ χ(j, p) = k}) = " +
						"Σ_{j∈S} 1 * card({p:num | p < 4 ∧ «paired»(j, p) = k})",
				},
				Derive(func(b *Argument) {
					S := b.FixAs[Set[E]]("S")
					b.FixAs[Prod[Prod[B, Nat], Prod[B, Nat]]]("k")
					copies := b.Assume()
					ports := b.Have(
						"a copy of S carries the socket k at the ports where its paired socket is k",
						"∀j:E. j ∈ S ⇒ {p:num | p < 4 ∧ χ(j, p) = k} = {p:num | p < 4 ∧ «paired»(j, p) = k}",
						BySets(copies, paired))
					counts := b.Have(
						"so it carries k as often as its paired sockets do",
						Statement{
							Binders: "∀j:E.",
							Hypotheses: []string{
								"j ∈ S",
							},
							Conclusion: "1 * card({p:num | p < 4 ∧ χ(j, p) = k}) = " +
								"1 * card({p:num | p < 4 ∧ «paired»(j, p) = k})",
						},
						By(ports))
					b.Show(
						"and the two sums agree term by term",
						By(
							counts,
							nat_sum.Congruence.At(
								S,
								b.TermAs[Fun[E, Nat]]("λj:E. 1 * card({p:num | p < 4 ∧ χ(j, p) = k})"),
								b.TermAs[Fun[E, Nat]]("λj:E. 1 * card({p:num | p < 4 ∧ «paired»(j, p) = k})"))))
				}))
			balance := a.Have(
				"the copies a choice puts above the records of T balance",
				"∀H:(num → E). H ∈ «choices» ⇒ disk_balanced(image(H, T), χ, λj:E. 1)",
				Derive(func(b *Argument) {
					H := b.FixAs[Fun[Nat, E]]("H")
					chosen := b.Assume()
					lies := b.Have(
						"H puts above each record of T a copy of it",
						"∀v:num. v ∈ T ⇒ H(v) ∈ F ∧ π(H(v)) = v",
						By(chosen, indexed_functions.IndexedFunctionsCoordinate))
					dartLabels := b.Have(
						"at every dart of T the chosen copy carries the label 0",
						"∀d:prod(num, num). d ∈ port_darts(T) ⇒ ℓ(H(fst(d)), snd(d)) = 0",
						By(lies, bare, port_map.PortDartMember))
					agree := b.Have(
						"so the labels agree along σ, whose wires join darts of T",
						"∀d:prod(num, num). d ∈ port_darts(T) ⇒ ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d))",
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							dart := c.Assume()
							c.Show(
								"both ends of the wire at d are darts of T",
								By(
									dart,
									portMap,
									dartLabels.At(d),
									dartLabels.At(c.TermAs[Prod[Nat, Nat]]("σ(d)")),
									port_map.PortMapOnDef.At(T, σ)))
						}))
					pairedBalance := b.Have(
						"so the paired sockets of the chosen copies balance (LiftBalance)",
						"disk_balanced(image(H, T), «paired», λj:E. 1)",
						By(
							portMap,
							joined,
							oneToOne,
							lies,
							agree,
							At(
								disk_knit.LiftBalance,
								κ,
								T,
								itself,
								σ,
								π,
								ℓ,
								b.TermAs[Fun2[E, Nat, Prod[Prod[B, Nat], Prod[B, Nat]]]]("«paired»"),
								H)))
					copies := b.Have(
						"the chosen copies are copies",
						"image(H, T) ⊆ F",
						BySets(lies))
					chosenCopies := b.TermAs[Set[E]]("image(H, T)")
					b.Show(
						"and counted over copies the sockets are the paired sockets",
						Unfold(disk_knit.DiskBalancedDef),
						Derive(func(c *Argument) {
							k := c.FixAs[Prod[Prod[B, Nat], Prod[B, Nat]]]("k")
							c.Show(
								"the counts at k and at its reverse are the paired ones",
								By(
									copies,
									sums.At(chosenCopies, k),
									sums.At(chosenCopies, c.TermAs[Prod[Prod[B, Nat], Prod[B, Nat]]]("pair_swap(k)")),
									pairedBalance.At(k)))
						}))
				}))
			all := a.Have(
				"so the choices whose copies balance are all the choices",
				"«balancing» = «choices»",
				Derive(func(b *Argument) {
					members := b.Have(
						"a choice balances",
						"∀G:(num → E). G ∈ «balancing» ⇔ G ∈ «choices»",
						b.ForEach(func(G *Expr[Fun[Nat, E]]) Action {
							return By(balance.At(G))
						}))
					b.Show(
						"so the two sets are one",
						By(
							members,
							set_basic.Extension.At(
								b.TermAs[Set[Fun[Nat, E]]]("«balancing»"),
								b.TermAs[Set[Fun[Nat, E]]]("«choices»"))))
				}))
			a.Show(
				"sum over the sets of copies through the choices",
				CalcEq(
					Leg(
						a.TermAs[Int]("Σ_{H∈«balancing»} Π_{v∈T} γ(H(v))"),
						"the lifts of T are the images of the choices whose copies balance",
						lifts.Rw(),
						By(
							oneToOneItself,
							At(
								disk_knit.LiftSections,
								F,
								π,
								T,
								itself,
								somewhere,
								a.TermAs[Fun[Set[E], Bool]]("λS:set(E). disk_balanced(S, χ, λj:E. 1)"),
								γ))),
					Leg(
						a.TermAs[Int]("Σ_{H∈«choices»} Π_{v∈T} γ(H(v))"),
						"every choice balances",
						By(all)),
					Leg(
						a.TermAs[Int]("Π_{v∈T} Σ_{j∈{j:E | j ∈ F ∧ π(j) = v}} γ(j)"),
						"over all the choices the products multiply out into the sums over the copies of each record",
						By(
							finiteT,
							finiteF,
							finite_set.FiniteRestrict,
							At(
								int_bounds.IntIndexedProductsSum,
								T,
								a.TermAs[Fun2[Nat, E, Bool]]("λv:num. {j:E | j ∈ F ∧ π(j) = v}"),
								somewhere,
								a.TermAs[Fun2[Nat, E, Int]]("λv:num. λj:E. γ(j)")))),
					FinalLeg(
						"and the copies of a record of T weigh the record",
						By(
							fibres,
							monoidal.Congruence.At(
								a.TermAs[Op[Int]]("int_mul"),
								T,
								a.TermAs[Fun[Nat, Int]]("λv:num. Σ_{j∈{j:E | j ∈ F ∧ π(j) = v}} γ(j)"),
								a.TermAs[Fun[Nat, Int]]("λq:num. g(q)")),
							int_ring.MonoidalMul,
							int_product.IntProductDef))))
		}),
})}
