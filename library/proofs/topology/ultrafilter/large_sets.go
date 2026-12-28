// large_sets.go — the large sets of an ultrafilter meet and enlarge: the
// whole index set is large, a large set is inhabited, a set that contains
// a large set or every common point of two or of three large sets is
// large, and three large sets have a common index.

package ultrafilter

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// UltraUniverse — the whole index set is large: either it or its
// complement is large, and its complement is the empty set, which is not.
var UltraUniverse = ultraUniverseThm{family.Add(registry.ProofEntry{
	Name: "UltraUniverse",
	Key:  "prop_8985148d23d9923b",
	Build: family.Theorem(Statement{
		Binders:    "∀U:set(set(I)).",
		Hypotheses: []string{"ultra_on(U)"},
		Conclusion: "{i:I | ⊤} ∈ U",
	}, func(a *Argument, U *Expr[Set[Set[I]]], ultra Fact) {
		a.Show(
			"the complement of the whole index set is empty, so the whole set is the large one",
			BySets(ultra, UltraOnDef.At(U)))
	}),
})}

// UltraInhabited — a large set has a point: the empty set is not large.
var UltraInhabited = ultraInhabitedThm{family.Add(registry.ProofEntry{
	Name: "UltraInhabited",
	Key:  "prop_fb86c6544c6cfb71",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(I)). ∀A:set(I).",
		Hypotheses: []string{
			"ultra_on(U)",
			"A ∈ U",
		},
		Conclusion: "∃i:I. i ∈ A",
	}, func(a *Argument, U *Expr[Set[Set[I]]], A *Expr[Set[I]], ultra, large Fact) {
		a.Show(
			"the empty set is not large, so the large set is not empty",
			By(ultra, large, UltraOnDef, set_basic.MemberNotEmpty.At(A)))
	}),
})}

// UltraSuperset — a set containing a large set of an ultrafilter is large:
// the pointwise inclusion is the upward-closure clause's inclusion.
var UltraSuperset = ultraSupersetThm{family.Add(registry.ProofEntry{
	Name: "UltraSuperset",
	Key:  "prop_d87f7820d6774363",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(I)). ∀A B:set(I).",
		Hypotheses: []string{
			"ultra_on(U)",
			"A ∈ U",
			"∀i:I. i ∈ A ⇒ i ∈ B",
		},
		Conclusion: "B ∈ U",
	}, func(a *Argument, U *Expr[Set[Set[I]]], A, B *Expr[Set[I]], ultra, large, inside Fact) {
		a.Show(
			"the large set lies in the containing set, which is therefore large",
			BySets(ultra, large, inside, UltraOnDef.At(U)))
	}),
})}

// UltraLargeOfTwo — a set that contains every common point of two large
// sets is large: the meet of the two is large and lies in it.
var UltraLargeOfTwo = ultraLargeOfTwoThm{family.Add(registry.ProofEntry{
	Name: "UltraLargeOfTwo",
	Key:  "prop_83d6b066a626cb3",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(I)). ∀A B C:set(I).",
		Hypotheses: []string{
			"ultra_on(U)",
			"A ∈ U",
			"B ∈ U",
			"∀i:I. i ∈ A ∧ i ∈ B ⇒ i ∈ C",
		},
		Conclusion: "C ∈ U",
	}, func(
		a *Argument,
		U *Expr[Set[Set[I]]],
		A, B, C *Expr[Set[I]],
		ultra, largeA, largeB, common Fact,
	) {
		meet := a.Have(
			"the meet of the two large sets is large",
			"A ∩ B ∈ U",
			By(ultra, largeA, largeB, UltraOnDef))
		inside := a.Have(
			"and it lies in the set of their common points",
			"A ∩ B ⊆ C",
			BySets(common))
		a.Show(
			"a set containing a large set is large",
			By(ultra, meet, inside, UltraOnDef))
	}),
})}

// UltraLargeOfThree — a set that contains every common point of three
// large sets is large: the meet of the first two is large, and the set
// contains every common point of that meet and the third.
var UltraLargeOfThree = ultraLargeOfThreeThm{family.Add(registry.ProofEntry{
	Name: "UltraLargeOfThree",
	Key:  "prop_9707cbe25d63e03a",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(I)). ∀A B C E:set(I).",
		Hypotheses: []string{
			"ultra_on(U)",
			"A ∈ U",
			"B ∈ U",
			"C ∈ U",
			"∀i:I. i ∈ A ∧ i ∈ B ∧ i ∈ C ⇒ i ∈ E",
		},
		Conclusion: "E ∈ U",
	}, func(
		a *Argument,
		U *Expr[Set[Set[I]]],
		A, B, C, E *Expr[Set[I]],
		ultra, largeA, largeB, largeC, common Fact,
	) {
		meet := a.Have(
			"the meet of the first two large sets is large",
			"A ∩ B ∈ U",
			By(ultra, largeA, largeB, UltraOnDef))
		a.Show(
			"the set contains every common point of that meet and the third large set",
			By(
				ultra,
				meet,
				largeC,
				common,
				UltraLargeOfTwo.At(U, a.TermAs[Set[I]]("A ∩ B"), C, E),
				set_basic.InInter))
	}),
})}

// UltraCommonIndex — three large sets have a common index: their meet is
// large, and a large set has a point.
var UltraCommonIndex = ultraCommonIndexThm{family.Add(registry.ProofEntry{
	Name: "UltraCommonIndex",
	Key:  "prop_e7522b52c5a215e9",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(I)). ∀A B C:set(I).",
		Hypotheses: []string{
			"ultra_on(U)",
			"A ∈ U",
			"B ∈ U",
			"C ∈ U",
		},
		Conclusion: "∃i:I. i ∈ A ∧ i ∈ B ∧ i ∈ C",
	}, func(
		a *Argument,
		U *Expr[Set[Set[I]]],
		A, B, C *Expr[Set[I]],
		ultra, largeA, largeB, largeC Fact,
	) {
		meet := a.Have(
			"the meet of the three large sets is large",
			"A ∩ B ∩ C ∈ U",
			By(ultra, largeA, largeB, largeC, UltraOnDef))
		a.Show(
			"a point of the large meet lies in all three",
			By(ultra, meet, UltraInhabited.At(U, a.TermAs[Set[I]]("A ∩ B ∩ C")), set_basic.InInter))
	}),
})}
