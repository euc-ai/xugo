package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotCodingExists gives one finite abelian alphabet for lifts and
// remainders. Tagging their positions keeps the two choices independent
// wherever they share an index and leaves the final remainder unpaired.
var RawSlotCodingExists = rawSlotCodingExistsThm{family.Add(registry.ProofEntry{
	Name: "RawSlotCodingExists",
	Key:  "prop_ff17f98c323fc786",
	Build: family.Theorem(Statement{
		Binders: "∀L:num. ∀A:(num → group_ops(num)).",
		Hypotheses: []string{
			"∀i:num. i ≤ L ⇒ abelian_group_on(A(i)) ∧ finite(A(i).carrier)",
		},
		Conclusion: "∃X:group_ops(num). ∃u r:(num → num → num). raw_slot_coding(L, A, X, u, r)",
	}, func(
		a *Argument,
		L *Expr[Nat],
		A *Arrow[Nat, GroupOps[Nat]],
		factors Fact,
	) {
		J, slots := a.LetAs[Set[Prod[Nat, Nat]]](
			"J", "image(λi:num. (i, 0), {i:num | i < L}) ∪ image(λi:num. (i, 1), {i:num | i ≤ L})")
		finiteSlots := a.Have(
			"Both tagged intervals are finite",
			"finite(J)",
			slots.Rw(),
			By(
				num_segment.FiniteBelowStrict.At(L),
				num_segment.FiniteBelow.At(L),
				finite_set.FiniteImage,
				finite_set.FiniteUnionImp))
		tags := a.Have(
			"A property of all slots can be checked separately on lifts and remainders",
			"∀P:(prod(num, num) → bool). "+
				"    (∀p:prod(num, num). p ∈ J ⇒ P(p)) ⇔ (∀i:num. i < L ⇒ P((i, 0))) ∧ (∀i:num. i ≤ L ⇒ P((i, 1)))",
			slots.Rw(),
			BySets())
		groups := a.Have(
			"Each slot inherits the finite abelian group of its index",
			"∀p:prod(num, num). p ∈ J ⇒ abelian_group_on(A(fst(p))) ∧ finite(A(fst(p)).carrier)",
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, Nat]]("p")
				active := b.Assume()
				bounded := b.Have(
					"Both intervals lie below or at L",
					"fst(p) ≤ L",
					BySets(slots, active, pairs.Fst, nat_order.LessEqOfLessThan))
				b.Show(
					"Use the given group at that index",
					By(bounded, factors.At(b.TermAs[Nat]("fst(p)"))))
			}))
		X, _, alphabet := a.Obtain2As[GroupOps[Nat], Fun2[Nat, Prod[Nat, Nat], Nat]](
			"Take the product over the disjoint union of slots",
			"∃X:group_ops(num). ∃d:(num → prod(num, num) → num). "+
				"    abelian_group_on(X) ∧ "+
				"    finite(X.carrier) ∧ "+
				"    (∀i:prod(num, num). i ∈ J ⇒ group_homomorphism(X, A(fst(i)), λx:num. d(x, i))) ∧ "+
				"    (∀x y:num. "+
				"        x ∈ X.carrier ∧ y ∈ X.carrier ∧ (∀i:prod(num, num). i ∈ J ⇒ d(x, i) = d(y, i)) ⇒ "+
				"        x = y) ∧ "+
				"    (∀v:(prod(num, num) → num). "+
				"        (∀i:prod(num, num). i ∈ J ⇒ v(i) ∈ A(fst(i)).carrier) ⇒ "+
				"        ∃x:num. x ∈ X.carrier ∧ (∀i:prod(num, num). i ∈ J ⇒ d(x, i) = v(i)))",
			By(
				finiteSlots,
				groups,
				group_homomorphism.FiniteProductGroup.At(
					J,
					a.TermAs[Fun[Prod[Nat, Nat], GroupOps[Nat]]]("λp:prod(num, num). A(fst(p))"))))
		parts := a.Conjuncts(
			alphabet,
			"The product is abelian",
			"The product is finite",
			"Each projection is a homomorphism",
			"The coordinates distinguish letters",
			"Each tuple has a letter")
		a.Take(X)
		a.Take(a.TermAs[Fun2[Nat, Nat, Nat]]("λx i:num. d(x, (i, 0))"))
		a.Take(a.TermAs[Fun2[Nat, Nat, Nat]]("λx i:num. d(x, (i, 1))"))
		a.Show(
			"Use the two families of projections as the decoding maps",
			Unfold(RawSlotCodingDef),
			SplitConj(
				Case(
					"Both families consist of group homomorphisms",
					By(
						parts[0],
						parts[1],
						factors,
						parts[2],
						tags.At(a.TermAs[Set[Prod[Nat, Nat]]](
							"λp:prod(num, num). group_homomorphism(X, A(fst(p)), λx:num. d(x, p))")),
						pairs.Fst)),
				Case(
					"A prescribed pair of lists determines a unique letter",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("v")
						b.FixAs[Fun[Nat, Nat]]("w")
						valid := b.Assume()
						F, combine := b.LetAs[Fun[Prod[Nat, Nat], Nat]](
							"F", "λp:prod(num, num). COND(snd(p) = 0, v(fst(p)), w(fst(p)))")
						read := b.Have(
							"The tags recover the two lists",
							"∀i:num. F((i, 0)) = v(i) ∧ F((i, 1)) = w(i)",
							combine.Rw(),
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							ByArith())
						admissible := b.Have(
							"The combined tuple is admissible in each slot",
							"∀p:prod(num, num). p ∈ J ⇒ F(p) ∈ A(fst(p)).carrier",
							By(
								read,
								valid,
								tags.At(b.TermAs[Set[Prod[Nat, Nat]]]("λp:prod(num, num). F(p) ∈ A(fst(p)).carrier")),
								pairs.Fst))
						x, letter := b.ObtainAs[Nat](
							"Choose the letter for this tuple",
							"∃x:num. x ∈ X.carrier ∧ (∀p:prod(num, num). p ∈ J ⇒ d(x, p) = F(p))",
							By(admissible, parts[4].At(F)))
						b.Take(x)
						b.Show(
							"The tagged coordinates characterize the letter",
							SplitConj(
								Case(
									"It gives the original lists on the required intervals",
									By(read, letter, tags.At(b.TermAs[Set[Prod[Nat, Nat]]]("λp:prod(num, num). d(x, p) = F(p)")))),
								Case(
									"Every other solution agrees throughout the product",
									Derive(func(g *Argument) {
										y := g.FixAs[Nat]("y")
										also := g.Assume()
										g.Show(
											"Separation by the projections gives equality",
											By(
												read,
												letter,
												also,
												tags.At(g.TermAs[Set[Prod[Nat, Nat]]]("λp:prod(num, num). d(y, p) = F(p)")),
												parts[3].At(y, x)))
									}))))
					}))))
	}),
})}
