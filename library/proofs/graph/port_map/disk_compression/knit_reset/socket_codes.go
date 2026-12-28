package knit_reset

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// SocketPairCodes — the sockets of finitely many records, each beside its reverse, are coded
// one-to-one by numbers below eight times the number of records, and the sockets of the records of
// a part P by numbers below eight times the size of P. Each record has four ports, so a set of
// records has at most eight sockets and reverses for each of its records. Number those of P below
// their count, the others from that count on, below the count of all.
var SocketPairCodes = socketPairCodesThm{family.Add(registry.ProofEntry{
	Name: "SocketPairCodes",
	Key:  "prop_cea55ea22e8d7601",
	Build: family.Theorem(Statement{
		Binders: "∀R P:set(A). ∀κ:(A → num → prod(B, B)).",
		Hypotheses: []string{
			"finite(R)",
			"P ⊆ R",
		},
		Conclusion: "∃c:(prod(B, B) → num). " +
			"    injective_on(«sockets»(R), c) ∧ " +
			"    (∀k:prod(B, B). k ∈ «sockets»(R) ⇒ c(k) < 8 * card(R)) ∧ " +
			"    (∀k:prod(B, B). k ∈ «sockets»(P) ⇒ c(k) < 8 * card(P))",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "λX:set(A). " +
				"    {κ(j, p) | j:A, p:num | j ∈ X ∧ p < 4} ∪ {pair_swap(κ(j, p)) | j:A, p:num | j ∈ X ∧ p < 4}"},
		},
	},
		func(a *Argument, R, P *Expr[Set[A]], κ *Arrow2[A, Nat, Prod[B, B]], finite, part Fact) {
			four := a.TermAs[Set[Nat]]("{i:num | i < 4}")
			counted := a.Have(
				"a finite set of records has at most eight sockets and reverses for each of its records",
				"∀X:set(A). finite(X) ⇒ finite(«sockets»(X)) ∧ card(«sockets»(X)) ≤ 8 * card(X)",
				Derive(func(b *Argument) {
					X := b.FixAs[Set[A]]("X")
					finiteX := b.Assume()
					ports := b.TermAs[Set[Prod[A, Nat]]]("set_cross(X, {i:num | i < 4})")
					read := b.TermAs[Fun[Prod[A, Nat], Prod[B, B]]]("λq:prod(A, num). κ(fst(q), snd(q))")
					reversed := b.TermAs[Fun[Prod[A, Nat], Prod[B, B]]](
						"λq:prod(A, num). pair_swap(κ(fst(q), snd(q)))")
					readAll := b.TermAs[Set[Prod[B, B]]](
						"image(λq:prod(A, num). κ(fst(q), snd(q)), set_cross(X, {i:num | i < 4}))")
					reversedAll := b.TermAs[Set[Prod[B, B]]](
						"image(λq:prod(A, num). pair_swap(κ(fst(q), snd(q))), set_cross(X, {i:num | i < 4}))")
					covered := b.Have(
						"every socket or reverse is read at a port of a record of X",
						"«sockets»(X) ⊆ "+
							"image(λq:prod(A, num). κ(fst(q), snd(q)), set_cross(X, {i:num | i < 4})) ∪ "+
							"image(λq:prod(A, num). pair_swap(κ(fst(q), snd(q))), set_cross(X, {i:num | i < 4}))",
						Simp(Fwd(set_basic.SubsetDef)),
						Derive(func(c *Argument) {
							c.FixAs[Prod[B, B]]("x")
							socket := c.Assume()
							j, p, port := c.Obtain2As[A, Nat](
								"x is read, as it stands or reversed, at a port p of a record j",
								"∃j:A. ∃p:num. j ∈ X ∧ p < 4 ∧ (x = κ(j, p) ∨ x = pair_swap(κ(j, p)))",
								BySets(socket))
							at := c.TermAs[Prod[A, Nat]]("(j, p)")
							pair := c.Have(
								"(j, p) is a port of X",
								"(j, p) ∈ set_cross(X, {i:num | i < 4})",
								BySets(port, set_product.InCross))
							both := c.Have(
								"so the socket at (j, p) and its reverse lie in the two images",
								"κ(j, p) ∈ image(λq:prod(A, num). κ(fst(q), snd(q)), set_cross(X, {i:num | i < 4})) ∧ "+
									"pair_swap(κ(j, p)) ∈ "+
									"image(λq:prod(A, num). pair_swap(κ(fst(q), snd(q))), set_cross(X, {i:num | i < 4}))",
								By(
									pair,
									pairs.Fst.At(j, p),
									pairs.Snd.At(j, p),
									set_image.FunInImage.At(read, ports, at),
									set_image.FunInImage.At(reversed, ports, at)))
							c.Show(
								"x is one of the two",
								By(both, port, set_basic.InUnion))
						}))
					portCount := b.Have(
						"X has four ports for each record",
						"finite(set_cross(X, {i:num | i < 4})) ∧ card(set_cross(X, {i:num | i < 4})) = card(X) * 4",
						By(
							finiteX,
							num_segment.FiniteBelowStrict,
							num_segment.CardBelowStrict,
							finite_set.FiniteProduct.At(X, four),
							cardinality.CardProduct.At(X, four)))
					images := b.Have(
						"the two images hold at most 8·card(X) sockets together",
						"finite(image(λq:prod(A, num). κ(fst(q), snd(q)), set_cross(X, {i:num | i < 4})) ∪ "+
							"    image(λq:prod(A, num). pair_swap(κ(fst(q), snd(q))), set_cross(X, {i:num | i < 4}))) ∧ "+
							"card(image(λq:prod(A, num). κ(fst(q), snd(q)), set_cross(X, {i:num | i < 4})) ∪ "+
							"    image(λq:prod(A, num). pair_swap(κ(fst(q), snd(q))), set_cross(X, {i:num | i < 4}))) ≤ "+
							"8 * card(X)",
						ByArith(
							portCount,
							finite_set.FiniteImage.At(read, ports),
							finite_set.FiniteImage.At(reversed, ports),
							cardinality.CardImageLe.At(read, ports),
							cardinality.CardImageLe.At(reversed, ports),
							finite_set.FiniteUnion,
							cardinality.CardUnionLe.At(readAll, reversedAll)))
					b.Show(
						"so the sockets and reverses, which they cover, are as few",
						ByArith(covered, images, finite_set.FiniteSubset, cardinality.CardSubset))
				}))
			socketsR := a.TermAs[Set[Prod[B, B]]]("«sockets»(R)")
			socketsP := a.TermAs[Set[Prod[B, B]]]("«sockets»(P)")
			rest := a.TermAs[Set[Prod[B, B]]]("«sockets»(R) ∖ «sockets»(P)")
			countP := a.TermAs[Nat]("card(«sockets»(P))")
			inside := a.Have(
				"P is finite, and its sockets are sockets of R",
				"finite(P) ∧ «sockets»(P) ⊆ «sockets»(R)",
				BySets(finite, part, finite_set.FiniteSubset))
			f, first := a.ObtainAs[Fun[Prod[B, B], Nat]](
				"number the sockets of P below their count",
				"∃f:(prod(B, B) → num). "+
					"    injective_on(«sockets»(P), f) ∧ (∀k:prod(B, B). k ∈ «sockets»(P) ⇒ f(k) < card(«sockets»(P)))",
				By(
					counted.At(P),
					inside,
					num_segment.FiniteNumberingFrom.At(socketsP, a.TermAs[Nat]("0")),
					nat_arith.AddLeftZeroClause.At(countP)))
			g, second := a.ObtainAs[Fun[Prod[B, B], Nat]](
				"and the other sockets of R from that count on",
				"∃g:(prod(B, B) → num). "+
					"    injective_on(«sockets»(R) ∖ «sockets»(P), g) ∧ "+
					"    (∀k:prod(B, B). "+
					"        k ∈ «sockets»(R) ∖ «sockets»(P) ⇒ "+
					"        card(«sockets»(P)) ≤ g(k) ∧ "+
					"        g(k) < card(«sockets»(P)) + card(«sockets»(R) ∖ «sockets»(P)))",
				By(counted.At(R), finite, num_segment.FiniteNumberingFrom.At(rest, countP), finite_set.FiniteDiff))
			sizes := a.Have(
				"the sockets of R are those of P and the others, and each set has at most eight for each record",
				"card(«sockets»(R)) = card(«sockets»(P)) + card(«sockets»(R) ∖ «sockets»(P)) ∧ "+
					"card(«sockets»(R)) ≤ 8 * card(R) ∧ "+
					"card(«sockets»(P)) ≤ 8 * card(P)",
				ByArith(
					counted.At(R),
					counted.At(P),
					finite,
					inside,
					cardinality.CardDiff.At(socketsR, socketsP),
					cardinality.CardSubset.At(socketsP, socketsR)))
			a.Take(a.TermAs[Fun[Prod[B, B], Nat]]("λk:prod(B, B). COND(k ∈ «sockets»(P), f(k), g(k))"))
			a.Show(
				"the sockets of P keep their numbers, and the others take theirs after them",
				SplitConj(
					Case(
						"two sockets of R with one number are one socket, and every number lies below 8·card(R)",
						SplitConj(
							Case(
								"two sockets with one number are one socket",
								Simp(Fwd(functions.InjectiveOnDef)),
								Derive(func(b *Argument) {
									b.FixAs[Prod[B, B]]("x")
									b.FixAs[Prod[B, B]]("y")
									same := b.Assume()
									b.Cases(b.TermAs[Bool]("x ∈ «sockets»(P)"))
									b.When(
										"if x is a socket of P",
										func(c *Argument, xInP Fact) {
											c.Cases(c.TermAs[Bool]("y ∈ «sockets»(P)"))
											c.When(
												"and so is y, the numbering of P tells them apart",
												func(d *Argument, yInP Fact) {
													equal := d.Have(
														"their numbers are those of P",
														"f(x) = f(y)",
														By(xInP, yInP, same))
													d.Show(
														"so x = y",
														By(equal, xInP, yInP, first, functions.InjectiveOnDef.At(socketsP, f)))
												})
											c.Otherwise(
												"but y is not, y has a larger number",
												func(d *Argument, yOut Fact) {
													equal := d.Have(
														"the number of x below the count is the number of y from it on",
														"f(x) = g(y) ∧ y ∈ «sockets»(R) ∖ «sockets»(P)",
														By(yOut, xInP, same, set_basic.InDiff))
													d.Show(
														"which cannot be",
														ByArith(xInP, equal, second, first))
												})
										})
									b.Otherwise(
										"if x is not a socket of P",
										func(c *Argument, xOut Fact) {
											c.Cases(c.TermAs[Bool]("y ∈ «sockets»(P)"))
											c.When(
												"but y is, x has the larger number",
												func(d *Argument, yInP Fact) {
													equal := d.Have(
														"the number of x from the count on is the number of y below it",
														"g(x) = f(y) ∧ x ∈ «sockets»(R) ∖ «sockets»(P)",
														By(xOut, yInP, same, set_basic.InDiff))
													d.Show(
														"which cannot be",
														ByArith(yInP, equal, second, first))
												})
											c.Otherwise(
												"and neither is y, the numbering of the others tells them apart",
												func(d *Argument, yOut Fact) {
													equal := d.Have(
														"their numbers are those of the others",
														"g(x) = g(y) ∧ x ∈ «sockets»(R) ∖ «sockets»(P) ∧ y ∈ «sockets»(R) ∖ «sockets»(P)",
														By(xOut, yOut, same, set_basic.InDiff))
													d.Show(
														"so x = y",
														By(second, equal, functions.InjectiveOnDef.At(rest, g)))
												})
										})
								})),
							Case(
								"every number lies below the count of the sockets of R",
								Derive(func(b *Argument) {
									k := b.FixAs[Prod[B, B]]("k")
									socket := b.Assume()
									b.Show(
										"a socket of P below the count of P, any other below the count of all",
										ByArith(socket, second, first, sizes, set_basic.InDiff.At(socketsR, socketsP, k)))
								})))),
					Case(
						"the sockets of P lie below the count of P",
						Derive(func(b *Argument) {
							b.FixAs[Prod[B, B]]("k")
							socket := b.Assume()
							b.Show(
								"a socket of P keeps its number below the count of P",
								ByArith(socket, first, sizes))
						}))))
		}),
})}
