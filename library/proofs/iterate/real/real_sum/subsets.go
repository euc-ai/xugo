// subsets.go — sums over the subsets of a set, the points of a cube, a
// subset being the coordinates that are set: the reindexing that reads a set
// of pairs with one second coordinate as a subset of the first coordinates
// (SubsetsSumCrossSingleton). A point m new to a finite set J splits the
// subsets of insert(m, J) into the subsets of J and those holding m
// (SubsetsSumInsert), so a sum over them folds onto the subsets of J, each X
// collecting its own term and that of insert(m, X) (SubsetsSumFold); the sum
// over the subsets holding m (SubsetsSumHoldingNew), and over those holding a
// point of J (SubsetsSumHoldingOld), folds onto the subsets of J alike. A sum
// over the subsets of two distinct points is its four terms (SubsetsSumPair).

package real_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// SubsetsSumCrossSingleton — a sum over the sets of pairs of J × {b} is
// the sum over the subsets of J, each set Z of pairs read through its
// slice at b: taking the slice and crossing with {b} are mutually inverse
// (monoidal's Reindex).
var SubsetsSumCrossSingleton = subsetsSumCrossSingletonThm{family.Add(registry.ProofEntry{
	Name: "SubsetsSumCrossSingleton",
	Key:  "prop_c1736195cee09a45",
	Build: family.Theorem(
		"∀J:set(A). ∀b:B. ∀f:(set(A) → real). "+
			"    Σ_{Z∈{Z:set(prod(A, B)) | Z ⊆ set_cross(J, {b})}} f({a:A | (a, b) ∈ Z}) = "+
			"    Σ_{X∈{X:set(A) | X ⊆ J}} f(X)",
		func(a *Argument, J *Expr[Set[A]], b *Expr[B], f *Arrow[Set[A], Real]) {
			point := a.TermAs[Set[B]]("{b}")
			back := a.Have(
				"a subset X of J, crossed with {b}, lies in J × {b} and has X as its slice",
				"∀X:set(A). X ⊆ J ⇒ set_cross(X, {b}) ⊆ set_cross(J, {b}) ∧ {a:A | (a, b) ∈ set_cross(X, {b})} = X",
				Derive(func(d *Argument) {
					X := d.FixAs[Set[A]]()
					inJ := d.Assume()
					d.Do(SplitConj(
						Case(
							"the cross grows with its first factor",
							By(inJ, set_order.SubsetRefl.At(point), set_product.CrossSubsetIff.At(X, J, point, point))),
						Case(
							"a pair (a, b) is in the cross of X with {b} exactly when a is in X",
							Simp(Fwd(set_product.InCross)),
							BySets())))
				}))
			forth := a.Have(
				"a set Z of pairs of J × {b} has its slice in J and is the cross of that slice with {b}",
				Statement{
					Binders:    "∀Z:set(prod(A, B)).",
					Hypotheses: []string{"Z ⊆ set_cross(J, {b})"},
					Conclusion: "{a:A | (a, b) ∈ Z} ⊆ J ∧ set_cross({a:A | (a, b) ∈ Z}, {b}) = Z",
				},
				Derive(func(d *Argument) {
					d.FixAs[Set[Prod[A, B]]]()
					atB := d.Assume()
					d.Do(SplitConj(
						Case(
							"a pair of Z has its first component in J",
							BySets(atB, set_product.InCross)),
						Case(
							"and a pair of Z is its first component with b",
							BySets(atB, set_product.InCrossProjections, pairs.PairEta))))
				}))
			a.Show(
				"so the slice at b matches the sets of pairs of J × {b} with the subsets of J",
				Simp(Fwd(RealSumDef)),
				By(
					back,
					forth,
					real_ring.MonoidalAdd,
					monoidal.Reindex.At(
						a.TermAs[Op[Real]]("real_add"),
						a.TermAs[Set[Set[Prod[A, B]]]]("{Z:set(prod(A, B)) | Z ⊆ set_cross(J, {b})}"),
						a.TermAs[Set[Set[A]]]("{X:set(A) | X ⊆ J}"),
						a.TermAs[Fun[Set[Prod[A, B]], Real]]("λZ:set(prod(A, B)). f({a:A | (a, b) ∈ Z})"),
						f,
						a.TermAs[Fun[Set[Prod[A, B]], Set[A]]]("λZ:set(prod(A, B)). {a:A | (a, b) ∈ Z}"),
						a.TermAs[Fun[Set[A], Set[Prod[A, B]]]]("λX:set(A). set_cross(X, {b})"))))
		}),
})}

// SubsetsSumInsert — a sum over the subsets of insert(m, J), for a point m new
// to the finite set J, is the sum over the subsets of J plus the sum over them of
// the term at insert(m, X): inserting m is one-to-one on the subsets of J, and
// its image is the subsets holding m, disjoint from the subsets of J.
var SubsetsSumInsert = subsetsSumInsertThm{family.Add(registry.ProofEntry{
	Name: "SubsetsSumInsert",
	Key:  "prop_bcc316b320afa4a4",
	Build: family.Theorem(Statement{
		Binders:    "∀m:A. ∀J:set(A). ∀f:(set(A) → real).",
		Hypotheses: []string{"finite(J)", "m ∉ J"},
		Conclusion: "sum({X:set(A) | X ⊆ insert(m, J)}, f) = " +
			"sum(«subsets», f) + Σ_{X∈«subsets»} f(insert(m, X))",
		Abbrev: Abbrev{
			{Name: "subsets", Text: "{X:set(A) | X ⊆ J}"},
			{Name: "holding", Text: "image(λX:set(A). insert(m, X), «subsets»)"},
		},
	}, func(a *Argument, m *Expr[A], J *Expr[Set[A]], f *Arrow[Set[A], Real], finiteJ, fresh Fact) {
		subsets := a.TermAs[Set[Set[A]]]("«subsets»")
		holding := a.TermAs[Set[Set[A]]]("«holding»")
		insertAt := a.TermAs[Fun[Set[A], Set[A]]]("λX:set(A). insert(m, X)")
		separate := a.Have(
			"no subset of J holds the new point m, which every inserted subset holds",
			"disjoint(«subsets», «holding»)",
			BySets(fresh))
		injective := a.Have(
			"deleting m from insert(m, X) gives back the subset X of J",
			"injective_on(«subsets», λX:set(A). insert(m, X))",
			Unfold(functions.InjectiveOnDef),
			BySets(fresh))
		reindex := a.Have(
			"so inserting m indexes the subsets holding m by the subsets of J",
			"sum(«holding», f) = Σ_{X∈«subsets»} f(insert(m, X))",
			By(injective, Image.At(subsets, insertAt, f), functions.ComposeApply))
		finiteSubsets := a.Have(
			"a finite set has finitely many subsets",
			"finite(«subsets»)",
			By(finiteJ, finite_set.FinitePowerset.At(J)))
		a.Show(
			"the subsets of insert(m, J) are the subsets of J and those holding m, so their disjoint sums add",
			Simp(Fwd(finite_set.PowersetClauses)),
			By(
				finiteSubsets,
				separate,
				reindex,
				finite_set.FiniteImage.At(insertAt, subsets),
				Union.At(subsets, holding, f)))
	}),
})}

// SubsetsSumFold — a sum over the subsets of insert(m, J), for a point m new to
// the finite set J, folds onto the subsets of J: each subset X of J collects its
// own term and the term of insert(m, X). The sum splits into the two sums over
// the subsets of J, and the two add termwise.
var SubsetsSumFold = subsetsSumFoldThm{family.Add(registry.ProofEntry{
	Name: "SubsetsSumFold",
	Key:  "prop_31e42fc78a11f5c1",
	Build: family.Theorem(Statement{
		Binders: "∀m:A. ∀J:set(A). ∀f:(set(A) → real).",
		Hypotheses: []string{
			"finite(J)",
			"m ∉ J",
		},
		Conclusion: "Σ_{X∈{X:set(A) | X ⊆ insert(m, J)}} f(X) = " +
			"Σ_{X∈{X:set(A) | X ⊆ J}} (f(X) + f(insert(m, X)))",
	},
		func(a *Argument, m *Expr[A], J *Expr[Set[A]], f *Arrow[Set[A], Real], finiteJ, fresh Fact) {
			a.Show(
				"split the sum at the new point, then add the two sums over the subsets of J termwise",
				By(
					finiteJ,
					fresh,
					SubsetsSumInsert.At(m, J, f),
					Add.At(
						f,
						a.TermAs[Fun[Set[A], Real]]("λX:set(A). f(insert(m, X))"),
						a.TermAs[Set[Set[A]]]("{X:set(A) | X ⊆ J}")),
					finite_set.FinitePowerset.At(J)))
		}),
})}

// SubsetsSumHoldingNew — for a point m new to the finite set J, the subsets of
// insert(m, J) that hold m are the sets insert(m, X) with X a subset of J, so a
// sum over them is a sum over the subsets of J. Silence the terms of the subsets
// missing m and fold: of X and insert(m, X), only the second is heard.
var SubsetsSumHoldingNew = subsetsSumHoldingNewThm{family.Add(registry.ProofEntry{
	Name: "SubsetsSumHoldingNew",
	Key:  "prop_c96a416c4eaecc8c",
	Build: family.Theorem(Statement{
		Binders: "∀m:A. ∀J:set(A). ∀f:(set(A) → real).",
		Hypotheses: []string{
			"finite(J)",
			"m ∉ J",
		},
		Conclusion: "Σ_{X∈{X:set(A) | X ⊆ insert(m, J) ∧ m ∈ X}} f(X) = " +
			"Σ_{X∈{X:set(A) | X ⊆ J}} f(insert(m, X))",
	},
		func(a *Argument, m *Expr[A], J *Expr[Set[A]], f *Arrow[Set[A], Real], finiteJ, fresh Fact) {
			indicator := a.Have(
				"of X ⊆ J and insert(m, X), only the second holds m",
				Statement{
					Binders:    "∀X:set(A).",
					Hypotheses: []string{"X ⊆ J"},
					Conclusion: "COND(m ∈ X, f(X), &0) + COND(m ∈ insert(m, X), f(insert(m, X)), &0) = f(insert(m, X))",
				},
				Derive(func(b *Argument) {
					X := b.FixAs[Set[A]]("X")
					inJ := b.Assume()
					outside := b.Have(
						"m is not in X",
						"m ∉ X",
						BySets(fresh, inJ))
					b.Show(
						"so only the second indicator is on",
						ByArith(outside, set_basic.InInsert.At(X, m, m)))
				}))
			a.Show(
				"restrict the sum to the subsets holding m, then fold it",
				By(
					finiteJ,
					fresh,
					indicator,
					SubsetsSumFold.At(m, J, a.TermAs[Fun[Set[A], Real]]("λX:set(A). COND(m ∈ X, f(X), &0)")),
					Restrict.At(
						a.TermAs[Set[Set[A]]]("{X:set(A) | X ⊆ insert(m, J)}"),
						a.TermAs[Set[Set[A]]]("λX:set(A). m ∈ X"),
						f),
					Congruence.At(
						a.TermAs[Set[Set[A]]]("{X:set(A) | X ⊆ J}"),
						a.TermAs[Fun[Set[A], Real]](
							"λX:set(A). COND(m ∈ X, f(X), &0) + COND(m ∈ insert(m, X), f(insert(m, X)), &0)"),
						a.TermAs[Fun[Set[A], Real]]("λX:set(A). f(insert(m, X))"))))
		}),
})}

// SubsetsSumHoldingOld — for a point m new to the finite set J and a point i of
// J, a sum over the subsets of insert(m, J) holding i folds onto the subsets of J
// holding i: X holds i exactly when insert(m, X) does, i not being m. Silence
// the terms of the subsets missing i on both sides and fold the first.
var SubsetsSumHoldingOld = subsetsSumHoldingOldThm{family.Add(registry.ProofEntry{
	Name: "SubsetsSumHoldingOld",
	Key:  "prop_ae1bd7b9089ea874",
	Build: family.Theorem(Statement{
		Binders: "∀m i:A. ∀J:set(A). ∀f:(set(A) → real).",
		Hypotheses: []string{
			"finite(J)",
			"m ∉ J",
			"i ∈ J",
		},
		Conclusion: "Σ_{X∈{X:set(A) | X ⊆ insert(m, J) ∧ i ∈ X}} f(X) = " +
			"Σ_{X∈{X:set(A) | X ⊆ J ∧ i ∈ X}} (f(X) + f(insert(m, X)))",
	},
		func(
			a *Argument,
			m, i *Expr[A],
			J *Expr[Set[A]],
			f *Arrow[Set[A], Real],
			finiteJ, fresh, inJ Fact,
		) {
			distinct := a.Have(
				"i is not the new point",
				"i ≠ m",
				By(Normalized, inJ, fresh))
			indicator := a.Have(
				"inserting m does not change whether i is in X",
				"∀X:set(A). "+
					"    COND(i ∈ X, f(X), &0) + COND(i ∈ insert(m, X), f(insert(m, X)), &0) = "+
					"    COND(i ∈ X, f(X) + f(insert(m, X)), &0)",
				a.ForEach(func(X *Expr[Set[A]]) Action {
					return ByArith(distinct, set_basic.InInsert.At(X, m, i))
				}))
			subsets := a.TermAs[Set[Set[A]]]("{X:set(A) | X ⊆ J}")
			holdsI := a.TermAs[Set[Set[A]]]("λX:set(A). i ∈ X")
			a.Show(
				"restrict both sums to the subsets holding i, and fold the first",
				By(
					finiteJ,
					fresh,
					indicator,
					SubsetsSumFold.At(m, J, a.TermAs[Fun[Set[A], Real]]("λX:set(A). COND(i ∈ X, f(X), &0)")),
					Restrict.At(a.TermAs[Set[Set[A]]]("{X:set(A) | X ⊆ insert(m, J)}"), holdsI, f),
					Restrict.At(
						subsets,
						holdsI,
						a.TermAs[Fun[Set[A], Real]]("λX:set(A). f(X) + f(insert(m, X))")),
					CongruenceEverywhere.At(
						subsets,
						a.TermAs[Fun[Set[A], Real]](
							"λX:set(A). COND(i ∈ X, f(X), &0) + COND(i ∈ insert(m, X), f(insert(m, X)), &0)"),
						a.TermAs[Fun[Set[A], Real]]("λX:set(A). COND(i ∈ X, f(X) + f(insert(m, X)), &0)"))))
		}),
})}

// SubsetsSumPair — a sum over the subsets of a pair {i, j} of two distinct
// points is the sum of its four terms, at ∅, {i}, {j} and {i, j}. Fold the sum
// at the point i onto the subsets of {j}, then at j onto the subsets of ∅, of
// which ∅ is the only one.
var SubsetsSumPair = subsetsSumPairThm{family.Add(registry.ProofEntry{
	Name: "SubsetsSumPair",
	Key:  "prop_14bc32bf46c753c0",
	Build: family.Theorem(Statement{
		Binders: "∀i j:A. ∀f:(set(A) → real).",
		Hypotheses: []string{
			"i ≠ j",
		},
		Conclusion: "Σ_{X∈{X:set(A) | X ⊆ {i, j}}} f(X) = f(∅) + f({i}) + f({j}) + f({i, j})",
	},
		func(a *Argument, i, j *Expr[A], f *Arrow[Set[A], Real], distinct Fact) {
			only := a.Have(
				"∅ is the only subset of ∅, so a sum over its subsets is its one term",
				"∀g:(set(A) → real). Σ_{X∈{X:set(A) | X ⊆ ∅}} g(X) = g(∅)",
				a.ForEach(func(*Expr[Fun[Set[A], Real]]) Action {
					return Chain(
						Simp(
							Fwd(finite_set.PowersetClauses),
							Fwd(Clauses),
							Fwd(finite_set.FiniteRules),
							Fwd(set_basic.NotInEmpty)),
						ByArith())
				}))
			fresh := a.Have(
				"i is new to the finite set {j}, and j to ∅",
				"finite({j}) ∧ i ∉ {j} ∧ finite(∅⟨A:A⟩) ∧ j ∉ ∅",
				BySets(distinct, finite_set.FiniteSing.At(j), finite_set.FiniteRules))
			a.Show(
				"fold the sum at i, then at j, and read the sum over the subsets of ∅",
				ByArith(
					fresh,
					only.At(a.TermAs[Fun[Set[A], Real]](
						"λX:set(A). f(X) + f(insert(i, X)) + (f(insert(j, X)) + f(insert(i, insert(j, X))))")),
					SubsetsSumFold.At(i, a.TermAs[Set[A]]("{j}"), f),
					At(
						SubsetsSumFold,
						j,
						a.TermAs[Set[A]]("∅"),
						a.TermAs[Fun[Set[A], Real]]("λX:set(A). f(X) + f(insert(i, X))"))))
		}),
})}
