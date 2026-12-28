package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// TermProductUnusedInputs — before a block is added, none of its inputs
// have been used and each still carries its initial value. Induct on the
// length of the prefix, keeping track of every remaining block.
var TermProductUnusedInputs = termProductUnusedInputsThm{family.Add(registry.ProofEntry{
	Name: "TermProductUnusedInputs",
	Key:  "prop_c0604a352c0ff09f",
	Build: family.Theorem(Statement{
		Binders: "∀B:set(P). " +
			"∀δ:(num → P). " +
			"∀r:num. " +
			"∀M:(P → set(num)). " +
			"∀N:(num → set(num)). " +
			"∀l:(num → num → A). " +
			"∀s:num.",
		Hypotheses: []string{
			"B = image(δ, «indices»)",
			"injective_on(«indices», δ)",
			"∀b c:P. b ∈ B ∧ c ∈ B ∧ b ≠ c ⇒ ∀m:num. ¬(m ∈ M(b) ∧ m ∈ M(c))",
			"N(0) = ∅",
			"∀k:num. k < r ⇒ N(suc(k)) = N(k) ∪ «block»(k) ∧ (∀m:num. m ∉ N(suc(k)) ⇒ l(suc(k), m) = l(k, m))",
			"s < r",
		},
		Conclusion: "(∀m:num. ¬(m ∈ N(s) ∧ m ∈ «block»(s))) ∧ (∀m:num. m ∈ «block»(s) ⇒ l(s, m) = l(0, m))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{j:num | j < r}"},
			{Name: "block", Text: "λi:num. M(δ(i))"},
		},
	}, func(
		a *Argument,
		B *Expr[Set[P]],
		δ *Arrow[Nat, P],
		r *Expr[Nat],
		M *Arrow[P, Set[Nat]],
		N *Arrow[Nat, Set[Nat]],
		l *Arrow2[Nat, Nat, A],
		s *Expr[Nat],
		listing, injective, disjoint, empty, extend, active Fact,
	) {
		listed := a.Have(
			"Every index in range names a block in B",
			"∀i:num. i < r ⇒ δ(i) ∈ B",
			BySets(listing))
		unused := a.Have(
			"Every block beyond the prefix retains all its inputs",
			"∀k j m:num. k ≤ j ∧ j < r ∧ m ∈ «block»(j) ⇒ m ∉ N(k) ∧ l(k, m) = l(0, m)",
			Derive(func(a *Argument) {
				a.Induct("k")
				a.Base(
					"The empty prefix uses no inputs",
					BySets(empty))
				a.Step(
					"Adding block k leaves each later block untouched",
					func(a *Argument, previous Fact) {
						k := a.TermAs[Nat]("k")
						j := a.FixAs[Nat]("j")
						m := a.FixAs[Nat]("m")
						later := a.Assume()
						bounds := a.Have(
							"Both indices lie in range and k precedes j",
							"k < r ∧ k ≠ j ∧ k ≤ j",
							ByArith(later))
						distinct := a.Have(
							"The listing gives different blocks at these indices",
							"δ(k) ≠ δ(j)",
							BySets(bounds, later, a.Unfolded(injective, functions.InjectiveOnDef).At(k, j)))
						outside := a.Have(
							"The input of block j lies outside block k",
							"m ∉ «block»(k)",
							By(bounds, later, distinct, listed.At(k), listed.At(j), disjoint.At(δ.Apply(k), δ.Apply(j), m)))
						a.Show(
							"The enlarged prefix still excludes this input, so its value is unchanged",
							BySets(bounds, later, outside, previous.At(j, m), extend.At(k)))
					})
			}))
		a.Show(
			"Take the first block after the prefix",
			ByArith(active, unused.At(s, s)))
	}),
})}
