package finite_set

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// InfiniteDisjointFibres — a set P is infinite when every point of an
// infinite set K has a point of P in relation with it and no point of P is in
// relation with two points of K: one point chosen on each fibre embeds K in P.
var InfiniteDisjointFibres = infiniteDisjointFibresThm{family.Add(registry.ProofEntry{
	Name: "InfiniteDisjointFibres",
	Key:  "prop_9e17c93cb29bc7af",
	Build: family.Theorem(Statement{
		Binders: "∀K:set(A). ∀P:set(B). ∀R:(A → B → bool).",
		Hypotheses: []string{
			"infinite(K)",
			"∀x:A. x ∈ K ⇒ ∃p:B. p ∈ P ∧ R(x, p)",
			"∀p:B. ∀x y:A. p ∈ P ∧ x ∈ K ∧ y ∈ K ∧ R(x, p) ∧ R(y, p) ⇒ x = y",
		},
		Conclusion: "infinite(P)",
	}, Opening(Unfold(InfiniteDef), func(
		a *Argument,
		K *Expr[Set[A]],
		P *Expr[Set[B]],
		R *Arrow2[A, B, Bool],
		fibres Fact,
	) {
		choose, samples := a.ObtainAs[Fun[A, B]](
			"choose a point on each fibre",
			"∃f:(A → B). ∀x:A. x ∈ K ⇒ f(x) ∈ P ∧ R(x, f(x))",
			By(
				fibres,
				functions.ChooseOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()).At(
					a.TermAs[Fun2[A, B, Bool]]("λx:A. λp:B. p ∈ P ∧ R(x, p)"), K)))
		separate := a.Have(
			"equal choices belong to the same fibre",
			"∀x y:A. x ∈ K ∧ y ∈ K ∧ f(x) = f(y) ⇒ x = y",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.FixAs[A]("y")
				same := b.Assume()
				b.Show(
					"a point determines its fibre",
					By(same, samples, fibres))
			}))
		injective := a.Have(
			"the choice embeds K in P",
			"injective_on(K, f) ∧ image(f, K) ⊆ P",
			BySets(separate, samples, functions.InjectiveOnDef.At(K, choose)))
		a.Show(
			"the image of the infinite set K is infinite",
			By(
				fibres,
				injective,
				FiniteSubset.At(a.TermAs[Set[B]]("image(f, K)"), P),
				FiniteImageInjEq.At(choose, K)))
	})),
})}
