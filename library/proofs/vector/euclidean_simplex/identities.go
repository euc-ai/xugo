// identities.go — the cosimplicial identities: the relations among the
// cofaces and the codegeneracies that, read through precomposition,
// become the simplicial identities of the singular simplices. Each is an
// equation of maps of sequences, true at every sequence, and each is index
// arithmetic on the three cases of the two definitions.

package euclidean_simplex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// CofaceCoface — for i < j, a zero inserted at i and then one at j is a
// zero inserted at j − 1 and then one at i: both composites put zeros at
// i and at j.
var CofaceCoface = cofaceCofaceThm{family.Add(registry.ProofEntry{
	Name: "CofaceCoface",
	Key:  "prop_3d3656c207ee32ae",
	Reading: "i < j is load-bearing: at i = j = 1 the two " +
		"sides are (t₀, 0, 0, t₁, …) and (0, 0, t₀, t₁, …).",
	Build: family.Theorem(Statement{
		Binders: "∀i j:num.",
		Hypotheses: []string{
			"i < j",
		},
		Conclusion: "euclidean_coface(j) ∘ euclidean_coface(i) = " +
			"euclidean_coface(i) ∘ euclidean_coface(j - 1)",
	}, func(a *Argument, i, j *Expr[Nat], ordered Fact) {
		a.Do(Funext())
		a.FixAs[point]("t")
		a.FixAs[Nat]("k")
		a.Do(Simp(Fwd(functions.ComposeApply), Fwd(EuclideanCofaceDef)))
		notBelowI := a.Unless(
			a.TermAs[Bool]("k < i"),
			"below i both sides read t(k)",
			Given(func(b *Argument, belowI Fact) {
				b.Do(ByArith(ordered, belowI))
			}))
		notAtI := a.Unless(
			a.TermAs[Bool]("k = i"),
			"at i both sides read the zero inserted there",
			Given(func(b *Argument, atI Fact) {
				b.Do(ByArith(ordered, atI))
			}))
		notBelowJ := a.Unless(
			a.TermAs[Bool]("k < j"),
			"between i and j both sides read t(k − 1)",
			Given(func(b *Argument, belowJ Fact) {
				b.Do(ByArith(notBelowI, notAtI, belowJ))
			}))
		notAtJ := a.Unless(
			a.TermAs[Bool]("k = j"),
			"at j both sides read the zero inserted there",
			Given(func(b *Argument, atJ Fact) {
				b.Do(ByArith(ordered, atJ))
			}))
		a.Show(
			"above j both sides read t(k − 2)",
			ByArith(ordered, notBelowJ, notAtJ))
	}),
})}

// CodegeneracyCodegeneracy — for i ≤ j, coordinates i and i + 1 added and
// then coordinates j and j + 1 of the result is coordinates j + 1 and
// j + 2 added and then coordinates i and i + 1: both composites put
// t(i) + t(i + 1) at i and t(j + 1) + t(j + 2) at j, three coordinates at
// once when i = j.
var CodegeneracyCodegeneracy = codegeneracyCodegeneracyThm{family.Add(registry.ProofEntry{
	Name: "CodegeneracyCodegeneracy",
	Key:  "prop_abbcca65c374bad5",
	Reading: "i ≤ j is load-bearing: at i = j both sides merge the one triple t(i), t(i " +
		"+ 1), t(i + 2) at place i, while at i = j + 1 they merge different triples — at j " +
		"= 0, t₀ + t₁ + t₂ at place 0 on the left and t₁ + t₂ + t₃ at place 1 on the right.",
	Build: family.Theorem(Statement{
		Binders: "∀i j:num.",
		Hypotheses: []string{
			"i ≤ j",
		},
		Conclusion: "euclidean_codegeneracy(j) ∘ euclidean_codegeneracy(i) = " +
			"euclidean_codegeneracy(i) ∘ euclidean_codegeneracy(j + 1)",
	}, func(a *Argument, i, j *Expr[Nat], ordered Fact) {
		a.Do(Funext())
		a.FixAs[point]("t")
		a.FixAs[Nat]("k")
		a.Do(Simp(Fwd(functions.ComposeApply), Fwd(EuclideanCodegeneracyDef)))
		notBelowI := a.Unless(
			a.TermAs[Bool]("k < i"),
			"below i both sides read t(k)",
			Given(func(b *Argument, belowI Fact) {
				b.Do(ByArith(ordered, belowI))
			}))
		notAtI := a.Unless(
			a.TermAs[Bool]("k = i"),
			"at i both sides add t(i) and t(i + 1), and t(i + 2) besides when i = j",
			Given(func(b *Argument, atI Fact) {
				distinct := b.Unless(
					b.TermAs[Bool]("i = j"),
					"at i = j both sides read t(i) + t(i + 1) + t(i + 2), grouped two ways",
					Given(func(c *Argument, same Fact) {
						c.Do(ByArith(same, atI))
					}))
				b.Show(
					"at i < j both sides read t(i) + t(i + 1)",
					ByArith(ordered, distinct, atI))
			}))
		notBelowJ := a.Unless(
			a.TermAs[Bool]("k < j"),
			"between i and j both sides read t(k + 1)",
			Given(func(b *Argument, belowJ Fact) {
				b.Do(ByArith(notBelowI, notAtI, belowJ))
			}))
		notAtJ := a.Unless(
			a.TermAs[Bool]("k = j"),
			"at j both sides read t(j + 1) + t(j + 2)",
			Given(func(b *Argument, atJ Fact) {
				b.Do(ByArith(notBelowI, notAtI, atJ))
			}))
		a.Show(
			"above j both sides read t(k + 2)",
			ByArith(ordered, notBelowJ, notAtJ))
	}),
})}

// CodegeneracyCofaceBelow — for i < j, a zero inserted at i and then
// coordinates j and j + 1 added is coordinates j − 1 and j added and then
// a zero inserted at i: both composites put a zero at i and the sum
// t(j − 1) + t(j) at j.
var CodegeneracyCofaceBelow = codegeneracyCofaceBelowThm{family.Add(registry.ProofEntry{
	Name: "CodegeneracyCofaceBelow",
	Key:  "prop_bb830a8d51628765",
	Reading: "i < j is load-bearing: at i = j the left side is " +
		"the identity (CodegeneracyCofaceIdentity) and the right " +
		"side is not — at j = 1 it sends t to (t₀ + t₁, 0, t₂, …).",
	Build: family.Theorem(Statement{
		Binders: "∀i j:num.",
		Hypotheses: []string{
			"i < j",
		},
		Conclusion: "euclidean_codegeneracy(j) ∘ euclidean_coface(i) = " +
			"euclidean_coface(i) ∘ euclidean_codegeneracy(j - 1)",
	}, func(a *Argument, i, j *Expr[Nat], ordered Fact) {
		a.Do(Funext())
		a.FixAs[point]("t")
		a.FixAs[Nat]("k")
		a.Do(Simp(Fwd(functions.ComposeApply), Fwd(EuclideanCofaceDef), Fwd(EuclideanCodegeneracyDef)))
		notBelowI := a.Unless(
			a.TermAs[Bool]("k < i"),
			"below i both sides read t(k)",
			Given(func(b *Argument, belowI Fact) {
				b.Do(ByArith(ordered, belowI))
			}))
		notAtI := a.Unless(
			a.TermAs[Bool]("k = i"),
			"at i both sides read the zero inserted there",
			Given(func(b *Argument, atI Fact) {
				b.Do(ByArith(ordered, atI))
			}))
		notBelowJ := a.Unless(
			a.TermAs[Bool]("k < j"),
			"between i and j both sides read t(k − 1)",
			Given(func(b *Argument, belowJ Fact) {
				b.Do(ByArith(notBelowI, notAtI, belowJ))
			}))
		notAtJ := a.Unless(
			a.TermAs[Bool]("k = j"),
			"at j both sides read the sum t(j − 1) + t(j)",
			Given(func(b *Argument, atJ Fact) {
				b.Do(ByArith(ordered, atJ))
			}))
		a.Show(
			"above j both sides read t(k)",
			ByArith(ordered, notBelowJ, notAtJ))
	}),
})}

// CodegeneracyCofaceIdentity — adding coordinates j and j + 1 undoes a
// zero inserted at j, and one inserted at j + 1: the inserted zero is
// added to its neighbour t(j) and the sequence closes up again.
var CodegeneracyCofaceIdentity = codegeneracyCofaceIdentityThm{family.Add(registry.ProofEntry{
	Name:    "CodegeneracyCofaceIdentity",
	Key:     "prop_9eeb006733be44ba",
	Reading: "Unconditional: the inserted zero is the summand added in at place j.",
	Build: family.Theorem(Statement{
		Binders: "∀j:num.",
		Conclusion: "euclidean_codegeneracy(j) ∘ euclidean_coface(j) = (λt:(num → real). t) ∧ " +
			"euclidean_codegeneracy(j) ∘ euclidean_coface(j + 1) = (λt:(num → real). t)",
	}, func(a *Argument, j *Expr[Nat]) {
		a.Do(Funext())
		a.Do(Simp(Fwd(functions.ComposeApply), Fwd(EuclideanCofaceDef), Fwd(EuclideanCodegeneracyDef)))
		a.Do(SplitConjAll(
			Case(
				"the zero inserted at j is added to t(j)",
				Derive(func(b *Argument) {
					b.FixAs[point]("t")
					b.FixAs[Nat]("k")
					notBelowJ := b.Unless(
						b.TermAs[Bool]("k < j"),
						"below j both sides read t(k)",
						Given(func(c *Argument, belowJ Fact) {
							c.Do(ByArith(belowJ))
						}))
					notAtJ := b.Unless(
						b.TermAs[Bool]("k = j"),
						"at j the left side reads 0 + t(j)",
						Given(func(c *Argument, atJ Fact) {
							c.Do(ByArith(atJ))
						}))
					b.Show(
						"above j both sides read t(k)",
						ByArith(notBelowJ, notAtJ))
				})),
			Case(
				"the zero inserted at j + 1 is added to t(j)",
				Derive(func(b *Argument) {
					b.FixAs[point]("t")
					b.FixAs[Nat]("k")
					notBelowJ := b.Unless(
						b.TermAs[Bool]("k < j"),
						"below j both sides read t(k)",
						Given(func(c *Argument, belowJ Fact) {
							c.Do(ByArith(belowJ))
						}))
					notAtJ := b.Unless(
						b.TermAs[Bool]("k = j"),
						"at j the left side reads t(j) + 0",
						Given(func(c *Argument, atJ Fact) {
							c.Do(ByArith(atJ))
						}))
					b.Show(
						"above j both sides read t(k)",
						ByArith(notBelowJ, notAtJ))
				}))))
	}),
})}

// CodegeneracyCofaceAbove — for j + 1 < i, a zero inserted at i and then
// coordinates j and j + 1 added is coordinates j and j + 1 added and then
// a zero inserted at i − 1: both composites put the sum t(j) + t(j + 1) at
// j and a zero at i − 1.
var CodegeneracyCofaceAbove = codegeneracyCofaceAboveThm{family.Add(registry.ProofEntry{
	Name: "CodegeneracyCofaceAbove",
	Key:  "prop_c4b44adc5f91fcef",
	Reading: "j + 1 < i is load-bearing: at i = j and at i = j + 1 the left side is the identity " +
		"(CodegeneracyCofaceIdentity) and the right side is not — at i = 1, j = 0 it sends t to (0, " +
		"t₀ + t₁, t₂, …); for i < j the composite commutes as CodegeneracyCofaceBelow says instead.",
	Build: family.Theorem(Statement{
		Binders: "∀i j:num.",
		Hypotheses: []string{
			"j + 1 < i",
		},
		Conclusion: "euclidean_codegeneracy(j) ∘ euclidean_coface(i) = " +
			"euclidean_coface(i - 1) ∘ euclidean_codegeneracy(j)",
	}, func(a *Argument, i, j *Expr[Nat], ordered Fact) {
		a.Do(Funext())
		a.FixAs[point]("t")
		a.FixAs[Nat]("k")
		a.Do(Simp(Fwd(functions.ComposeApply), Fwd(EuclideanCofaceDef), Fwd(EuclideanCodegeneracyDef)))
		notBelowJ := a.Unless(
			a.TermAs[Bool]("k < j"),
			"below j both sides read t(k)",
			Given(func(b *Argument, belowJ Fact) {
				b.Do(ByArith(ordered, belowJ))
			}))
		notAtJ := a.Unless(
			a.TermAs[Bool]("k = j"),
			"at j both sides read the sum t(j) + t(j + 1)",
			Given(func(b *Argument, atJ Fact) {
				b.Do(ByArith(ordered, atJ))
			}))
		notBelowInserted := a.Unless(
			a.TermAs[Bool]("k < i - 1"),
			"between j and i − 1 both sides read t(k + 1)",
			Given(func(b *Argument, belowInserted Fact) {
				b.Do(ByArith(notBelowJ, notAtJ, belowInserted))
			}))
		notAtInserted := a.Unless(
			a.TermAs[Bool]("k = i - 1"),
			"at i − 1 both sides read the zero inserted there",
			Given(func(b *Argument, atInserted Fact) {
				b.Do(ByArith(ordered, atInserted))
			}))
		a.Show(
			"above i − 1 both sides read t(k)",
			ByArith(ordered, notBelowInserted, notAtInserted))
	}),
})}
