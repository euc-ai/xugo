package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PartsListing — finitely many parts whose windows cover a set of records with one root are listed
// one-to-one by the numbers below their number, which is positive, and the listed windows hold
// exactly the records of the set. The set holds its root, so it is not empty and neither is the
// set of its parts; a finite set is listed one-to-one below its size (FiniteEnumeration), and a
// record lies in a listed window exactly when it lies in the window of a part.
var PartsListing = partsListingThm{family.Add(registry.ProofEntry{
	Name: "PartsListing",
	Key:  "prop_87c5dc9e63b41ec1",
	Reading: "P is a finite set of parts, U(x) the window of the part x and ρ(x, u) the " +
		"record at its vertex u, so that image(ρ(x), U(x)) are the records of x; t(j) = 1 " +
		"marks the root. The listing y sends the numbers below card(P) one-to-one onto P.",
	Build: family.Theorem(Statement{
		Binders: "∀t:(A → num). ∀U:(C → set(num)). ∀ρ:(C → num → A). ∀T:set(A). ∀P:set(C).",
		Hypotheses: []string{
			"finite(P)",
			"⋃image(λx:C. image(ρ(x), U(x)), P) = T",
			"card({j:A | j ∈ T ∧ t(j) = 1}) = 1",
		},
		Conclusion: "∃y:(num → C). " +
			"    0 < card(P) ∧ " +
			"    (∀i:num. i < card(P) ⇒ y(i) ∈ P) ∧ " +
			"    (∀x:C. x ∈ P ⇒ ∃i:num. i < card(P) ∧ y(i) = x) ∧ " +
			"    (∀g h:num. g < card(P) ∧ h < card(P) ∧ y(g) = y(h) ⇒ g = h) ∧ " +
			"    ⋃image(λj:num. image(ρ(y(j)), U(y(j))), {j:num | j < card(P)}) = T",
	},
		func(
			a *Argument,
			t *Arrow[A, Nat],
			U *Arrow[C, Set[Nat]],
			ρ *Arrow2[C, Nat, A],
			T *Expr[Set[A]],
			P *Expr[Set[C]],
			finiteP, union, oneRoot Fact,
		) {
			below := a.TermAs[Set[Nat]]("{i:num | i < card(P)}")
			rootSet := a.Have(
				"T holds its root",
				"{j:A | j ∈ T ∧ t(j) = 1} ≠ ∅",
				ByArith(oneRoot, cardinality.CardClauses))
			nonempty := a.Have(
				"so P is not empty, the windows of its parts covering T",
				"P ≠ ∅",
				BySets(rootSet, union))
			positive := a.Have(
				"and its number of parts is positive",
				"0 < card(P)",
				ByArith(nonempty, finiteP, cardinality.CardEqZero.At(P)))
			y, listing := a.ObtainAs[Fun[Nat, C]](
				"a finite set is listed one-to-one by the numbers below its size",
				"∃y:(num → C). "+
					"    (∀i:num. i < card(P) ⇒ y(i) ∈ P) ∧ "+
					"    (∀x:C. x ∈ P ⇒ ∃i:num. i < card(P) ∧ y(i) = x) ∧ "+
					"    injective_on({i:num | i < card(P)}, y)",
				By(finiteP, num_segment.FiniteEnumeration.At(P)))
			list := a.Conjuncts(
				listing,
				"y lists parts",
				"every part is listed",
				"once")
			listed, everyListed, once := list[0], list[1], list[2]
			yInjective := a.Have(
				"numbers below the size listing one part are one",
				"∀g h:num. g < card(P) ∧ h < card(P) ∧ y(g) = y(h) ⇒ g = h",
				By(once, functions.InjectiveOnDef.At(below, y)))
			rowMembers := a.Have(
				"a record of the listed windows lies in one of them",
				"∀r:A. "+
					"    r ∈ ⋃image(λj:num. image(ρ(y(j)), U(y(j))), {j:num | j < card(P)}) ⇔ "+
					"    ∃j:num. j < card(P) ∧ r ∈ image(ρ(y(j)), U(y(j)))",
				BySets())
			unionMembers := a.Have(
				"a record of the windows of the parts lies in the window of a part",
				"∀r:A. r ∈ ⋃image(λx:C. image(ρ(x), U(x)), P) ⇔ ∃x:C. x ∈ P ∧ r ∈ image(ρ(x), U(x))",
				BySets())
			sameMembers := a.Have(
				"the listed windows hold the records of the windows of the parts",
				"∀r:A. "+
					"    r ∈ ⋃image(λj:num. image(ρ(y(j)), U(y(j))), {j:num | j < card(P)}) ⇔ "+
					"    r ∈ ⋃image(λx:C. image(ρ(x), U(x)), P)",
				Derive(func(p *Argument) {
					r := p.FixAs[A]("r")
					p.Iff()
					p.Forward(
						"a record of a listed window is a record of the window of a part",
						func(e *Argument, row Fact) {
							j, at := e.ObtainAs[Nat](
								"it lies in the window listed at j",
								"∃j:num. j < card(P) ∧ r ∈ image(ρ(y(j)), U(y(j)))",
								By(row, rowMembers.At(r)))
							e.Show(
								"and y(j) is a part",
								By(at, listed.At(j), unionMembers.At(r)))
						})
					p.Backward(
						"a record of the window of a part is a record of a listed window",
						func(e *Argument, held Fact) {
							x, at := e.ObtainAs[C](
								"it lies in the window of a part x",
								"∃x:C. x ∈ P ∧ r ∈ image(ρ(x), U(x))",
								By(held, unionMembers.At(r)))
							_, atJ := e.ObtainAs[Nat](
								"x is listed at j",
								"∃j:num. j < card(P) ∧ y(j) = x",
								By(at, everyListed.At(x)))
							e.Show(
								"so the record lies in the window listed at j",
								By(at, atJ, rowMembers.At(r)))
						})
				}))
			rowsAreT := a.Have(
				"so the listed windows hold exactly the records of T",
				"⋃image(λj:num. image(ρ(y(j)), U(y(j))), {j:num | j < card(P)}) = T",
				By(sameMembers, union, set_basic.Extension))
			a.Take(y)
			a.Show(
				"y lists the parts one-to-one below their positive number",
				By(positive, listed, everyListed, yInjective, rowsAreT))
		}),
})}
