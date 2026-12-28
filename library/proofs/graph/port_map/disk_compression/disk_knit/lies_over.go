package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskLiesOverTransfer — configurations lying over O through Φ carry the lying over to sets Y they
// are read off one-to-one through ψ, when each S ∈ Y has the exponent, the charges and the weight of
// ψ(S): the weights of O are the same sums, indexed by Y through ψ.
var DiskLiesOverTransfer = diskLiesOverTransferThm{family.Add(registry.ProofEntry{
	Name: "DiskLiesOverTransfer",
	Key:  "prop_28a98584827c4d6f",
	Build: family.Theorem(Statement{
		Binders: "∀d:num. " +
			"∀O:set(set(D)). " +
			"∀e':(D → int). " +
			"∀c':(D → num → int). " +
			"∀ω:(set(D) → int). " +
			"∀Φ:(set(E) → set(D)). " +
			"∀X:set(set(E)). " +
			"∀e g:(E → int). " +
			"∀c:(E → num → int). " +
			"∀Y:set(set(C)). " +
			"∀ψ:(set(C) → set(E)). " +
			"∀f h:(C → int). " +
			"∀χ:(C → num → int).",
		Hypotheses: []string{
			"disk_lies_over(d, O, e', c', ω, Φ, X, e, c, g)",
			"bijective_on(Y, X, ψ)",
			"∀S:set(C). " +
				"    S ∈ Y ⇒ " +
				"    Σ_{j∈ψ(S)} e(j) = Σ_{j∈S} f(j) ∧ " +
				"    (∀k:num. k < d ⇒ Σ_{j∈ψ(S)} c(j, k) = Σ_{j∈S} χ(j, k)) ∧ " +
				"    Π_{j∈ψ(S)} g(j) = Π_{j∈S} h(j)",
		},
		Conclusion: "disk_lies_over(d, O, e', c', ω, λS:set(C). Φ(ψ(S)), Y, f, χ, h)",
	}, func(
		a *Argument,
		d *Expr[Nat],
		O *Expr[Set[Set[D]]],
		e1 *Arrow[D, Int],
		c1 *Arrow2[D, Nat, Int],
		ω *Arrow[Set[D], Int],
		Φ *Arrow[Set[E], Set[D]],
		X *Expr[Set[Set[E]]],
		e, g *Arrow[E, Int],
		c *Arrow2[E, Nat, Int],
		Y *Expr[Set[Set[C]]],
		ψ *Arrow[Set[C], Set[E]],
		f, h *Arrow[C, Int],
		χ *Arrow2[C, Nat, Int],
		lies, listing, same Fact,
	) {
		lying := a.Conjuncts(
			a.Unfolded(lies, DiskLiesOverDef),
			"X is finite",
			"each configuration of X lies over a set of O with its exponent and charges",
			"and the weight of a set of O sums the weights of the configurations over it")
		finiteX, over, weights := lying[0], lying[1], lying[2]
		read := a.Conjuncts(
			a.Unfolded(listing, functions.BijectiveOnDef),
			"ψ is one-to-one on Y",
			"and carries Y onto X")
		oneToOne, onto := read[0], read[1]
		finiteY := a.Have(
			"so Y is finite",
			"finite(Y)",
			By(Normalized, finiteX, onto, oneToOne, finite_set.FiniteImageInjEq.At(ψ, Y)))
		carried := a.Have(
			"each configuration of Y lies through ψ over a set of O with its exponent and charges",
			Statement{
				Binders:    "∀S:set(C).",
				Hypotheses: []string{"S ∈ Y"},
				Conclusion: "Φ(ψ(S)) ∈ O ∧ " +
					"Σ_{q∈Φ(ψ(S))} e'(q) = Σ_{j∈S} f(j) ∧ " +
					"(∀k:num. k < d ⇒ Σ_{q∈Φ(ψ(S))} c'(q, k) = Σ_{j∈S} χ(j, k))",
			},
			Derive(func(b *Argument) {
				S := b.FixAs[Set[C]]("S")
				inY := b.Assume()
				image := b.TermAs[Set[E]]("ψ(S)")
				inX := b.Have(
					"ψ(S) is a configuration of X",
					"ψ(S) ∈ X",
					BySets(onto, inY))
				b.Show(
					"it lies over a set of O, and S has its exponent and charges",
					By(inX, inY, over.At(image), same.At(S)))
			}))
		weighted := a.Have(
			"the weight of a set of O sums the weights of the configurations of Y over it",
			"∀T:set(D). T ∈ O ⇒ ω(T) = Σ_{S∈{S:set(C) | S ∈ Y ∧ Φ(ψ(S)) = T}} Π_{j∈S} h(j)",
			Derive(func(b *Argument) {
				T := b.FixAs[Set[D]]("T")
				inO := b.Assume()
				fibre := b.TermAs[Set[Set[C]]]("{S:set(C) | S ∈ Y ∧ Φ(ψ(S)) = T}")
				within := b.Have(
					"the configurations of Y over T are configurations of Y",
					"{S:set(C) | S ∈ Y ∧ Φ(ψ(S)) = T} ⊆ Y",
					BySets())
				image := b.Have(
					"ψ carries them onto the configurations of X over T",
					"image(ψ, {S:set(C) | S ∈ Y ∧ Φ(ψ(S)) = T}) = {S:set(E) | S ∈ X ∧ Φ(S) = T}",
					BySets(onto))
				injective := b.Have(
					"one-to-one",
					"injective_on({S:set(C) | S ∈ Y ∧ Φ(ψ(S)) = T}, ψ)",
					By(oneToOne, within, functions.InjectiveOnSubset.At(ψ, fibre, Y)))
				reindexed := b.Have(
					"so the sum over the configurations of X over T is read through ψ",
					"Σ_{S∈{S:set(E) | S ∈ X ∧ Φ(S) = T}} Π_{j∈S} g(j) = "+
						"Σ_{S∈{S:set(C) | S ∈ Y ∧ Φ(ψ(S)) = T}} Π_{j∈ψ(S)} g(j)",
					By(
						image,
						injective,
						int_sum.Image.At(fibre, ψ, b.TermAs[Fun[Set[E], Int]]("λR:set(E). Π_{j∈R} g(j)"))))
				termwise := b.Have(
					"where the weight of each ψ(S) is the weight of S",
					"∀S:set(C). S ∈ {S:set(C) | S ∈ Y ∧ Φ(ψ(S)) = T} ⇒ Π_{j∈ψ(S)} g(j) = Π_{j∈S} h(j)",
					By(same, within, set_basic.SubsetDef))
				products := b.Have(
					"so it is the sum of the weights of the configurations of Y over T",
					"Σ_{S∈{S:set(C) | S ∈ Y ∧ Φ(ψ(S)) = T}} Π_{j∈ψ(S)} g(j) = "+
						"Σ_{S∈{S:set(C) | S ∈ Y ∧ Φ(ψ(S)) = T}} Π_{j∈S} h(j)",
					By(
						termwise,
						int_sum.Congruence.At(
							fibre,
							b.TermAs[Fun[Set[C], Int]]("λS:set(C). Π_{j∈ψ(S)} g(j)"),
							b.TermAs[Fun[Set[C], Int]]("λS:set(C). Π_{j∈S} h(j)"))))
				b.Show(
					"and the weight of T is the first sum",
					By(inO, weights.At(T), reindexed, products))
			}))
		a.Show(
			"so the configurations of Y lie over O through ψ and Φ",
			Simp(Fwd(DiskLiesOverDef)),
			By(finiteY, carried, weighted))
	}),
})}
