package num_segment

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	card "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	fs "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	cross "github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteTupleAddresses — a finite family of finite coordinate blocks has
// disjoint addresses in the initial segment below the number of its cells.
// Compatible entries paste into a single everywhere carrier-valued tuple by
// filling unused addresses.
var FiniteTupleAddresses = finiteTupleAddressesThm{family.Add(registry.ProofEntry{
	Name: "FiniteTupleAddresses",
	Key:  "prop_99db0643b932d902",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "slots", Text: "{h:num|h<card(set_cross(B,T))}"},
	}, Binders: "∀B:set(C). ∀T:set(num).",
		Hypotheses: []string{"finite(B)", "finite(T)"},
		Conclusion: "∃j:(C→num→num). " +
			"    (∀b:C. ∀i:num. b∈B ∧ i∈T ⇒ j(b,i)∈«slots») ∧ " +
			"    (∀b c:C. ∀i h:num. b∈B ∧ c∈B ∧ i∈T ∧ h∈T ∧ j(b,i)=j(c,h) ⇒ b=c ∧ i=h) ∧ " +
			"    (∀k:set(A). ∀e:A. ∀v:(C→num→A). " +
			"        e∈k ∧ (∀b:C. ∀i:num. b∈B ∧ i∈T ⇒ v(b,i)∈k) ⇒ " +
			"        ∃ρ:(num→A). (∀h:num. ρ(h)∈k) ∧ (∀b:C. ∀i:num. b∈B ∧ i∈T ⇒ ρ(j(b,i))=v(b,i)))",
	}, func(a *Argument, B *Expr[Set[C]], T *Expr[Set[Nat]], fb, ft Fact) {
		type cell = Prod[C, Nat]
		X := a.TermAs[Set[cell]]("set_cross(B,T)")
		S := a.TermAs[Set[Nat]]("«slots»")
		N := a.TermAs[Nat]("card(set_cross(B,T))")
		size := a.Have(
			"the product is finite and the initial segment has the same size",
			"finite(set_cross(B,T)) ∧ finite(«slots») ∧ card(«slots»)=card(set_cross(B,T))",
			By(fb, ft, fs.FiniteProduct.At(B, T), HasSizeBelowStrict.At(N), card.HasSizeDef.At(S, N)))
		_, _, inv := a.Obtain2As[Fun[cell, Nat], Fun[Nat, cell]](
			"number the cells and retain the decoding map",
			"∃f:(prod(C,num)→num). ∃g:(num→prod(C,num)). "+
				"    (∀p:prod(C,num). p∈set_cross(B,T) ⇒ f(p)∈«slots» ∧ g(f(p))=p) ∧ "+
				"    (∀h:num. h∈«slots» ⇒ g(h)∈set_cross(B,T) ∧ f(g(h))=h)",
			By(size, card.CardEqMutualInverses.At(X, S)),
			Named("f", "g"))
		laws := a.Conjuncts(
			inv,
			"the decoder returns the original cell",
			"each address in range decodes into the product")
		j := a.TermAs[Fun[C, Fun[Nat, Nat]]]("λb:C. λi:num. f((b,i))")
		idx := a.Have(
			"each active local coordinate gets an address and decodes to its row and column",
			"∀b:C. ∀i:num. b∈B ∧ i∈T ⇒ f((b,i))∈«slots» ∧ g(f((b,i)))=(b,i)",
			Derive(func(b *Argument) {
				x := b.FixAs[C]("b")
				i := b.FixAs[Nat]("i")
				in := b.Assume()
				b.Show(
					"apply the inverse law at this pair",
					By(in, cross.InCross.At(B, T, x, i), laws[0].At(b.TermAs[cell]("(b,i)"))))
			}))
		inj := a.Have(
			"equal addresses have equal row and column",
			"∀b c:C. ∀i h:num. b∈B ∧ c∈B ∧ i∈T ∧ h∈T ∧ f((b,i))=f((c,h)) ⇒ b=c ∧ i=h",
			Derive(func(b *Argument) {
				x := b.FixAs[C]("b")
				y := b.FixAs[C]("c")
				i := b.FixAs[Nat]("i")
				h := b.FixAs[Nat]("h")
				in := b.Assume()
				eq := b.Have(
					"decoding equal addresses gives the same pair",
					"(b,i)=(c,h)",
					By(in, idx.At(x, i), idx.At(y, h)))
				b.Show(
					"compare the two components",
					By(eq, pairs.PairEq.At(x, i, y, h)))
			}))
		pack := a.Have(
			"any set-valued array on the blocks extends to an everywhere defined tuple",
			Statement{
				Binders: "∀k:set(A). ∀e:A. ∀v:(C → num → A).",
				Hypotheses: []string{
					"e ∈ k",
					"∀b:C. ∀i:num. b ∈ B ∧ i ∈ T ⇒ v(b, i) ∈ k",
				},
				Conclusion: "∃ρ:(num → A). " +
					"    (∀h:num. ρ(h) ∈ k) ∧ (∀b:C. ∀i:num. b ∈ B ∧ i ∈ T ⇒ ρ(f((b, i))) = v(b, i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("k")
				b.FixAs[A]("e")
				b.FixAs[Fun[C, Fun[Nat, A]]]("v")
				in := b.Assume()
				props := b.Conjuncts(
					in,
					"the filler belongs to the value set",
					"each active entry belongs to it")
				def := b.Let("ρ", b.Term("λh:num. COND(h∈«slots»,v(fst(g(h)),snd(g(h))),e)"))
				total := b.Have(
					"decode inside the segment and use the filler outside it",
					"∀h:num. ρ(h)∈k",
					Derive(func(z *Argument) {
						h := z.FixAs[Nat]("h")
						z.Cases(z.Term("h∈«slots»"))
						z.When(
							"decode an active cell",
							func(d *Argument, mem Fact) {
								comps := d.Have(
									"the decoded components belong to the two index sets",
									"fst(g(h))∈B ∧ snd(g(h))∈T",
									By(mem, laws[1].At(h), cross.InCrossProjections.At(B, T, d.TermAs[cell]("g(h)"))))
								d.Show(
									"read its assigned value",
									By(def, mem, comps, props[1].At(d.TermAs[C]("fst(g(h))"), d.TermAs[Nat]("snd(g(h))"))))
							})
						z.Otherwise(
							"use the supplied filler",
							func(d *Argument, out Fact) {
								d.Show(
									"the filler is in the carrier",
									By(def, out, props[0]))
							})
					}))
				match := b.Have(
					"each active entry is returned by its address",
					"∀b:C. ∀i:num. b∈B ∧ i∈T ⇒ ρ(f((b,i)))=v(b,i)",
					Derive(func(z *Argument) {
						x := z.FixAs[C]("b")
						i := z.FixAs[Nat]("i")
						mem := z.Assume()
						z.Show(
							"decode this pair and take its two projections",
							By(mem, def, idx.At(x, i), pairs.Fst.At(x, i), pairs.Snd.At(x, i)))
					}))
				b.Take(b.TermAs[Fun[Nat, A]]("ρ"))
				b.Show(
					"use the tuple just constructed",
					By(total, match))
			}))
		a.Take(j)
		a.Show(
			"the cell addresses have all claimed properties",
			By(idx, inj, pack))
	}),
})}
