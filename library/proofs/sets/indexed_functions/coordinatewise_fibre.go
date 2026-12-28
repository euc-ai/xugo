// coordinatewise_fibre.go — the fibre of a map applied coordinate by coordinate.

package indexed_functions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CoordinatewiseFibre — the fibre of a map applied coordinate by coordinate is the set of the
// indexed functions over the coordinate fibres: let Φ(i) be applied to the coordinate i ∈ J of an
// indexed function and the result be completed off J by w. Then the indexed functions over the
// factors X that are sent to a function Y agreeing with w off J are the indexed functions whose
// coordinate at every i ∈ J is a point of X(i) that Φ(i) sends to Y(i). A function sent to Y has
// every active coordinate sent to that of Y, the equation read at the index; conversely the image
// agrees with Y at every index, on J by the coordinates and off J because both are w.
var CoordinatewiseFibre = coordinatewiseFibreThm{family.Add(registry.ProofEntry{
	Name: "CoordinatewiseFibre",
	Key:  "prop_1ef2ebad44caeb3b",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(A). ∀z:(A → B). ∀X:(A → set(B)). ∀w:(A → C). ∀Φ:(A → B → C). ∀Y:(A → C).",
		Hypotheses: []string{
			"∀i:A. i ∉ J ⇒ Y(i) = w(i)",
		},
		Conclusion: "{f:A → B | " +
			"    f ∈ indexed_functions(J, z, X) ∧ (λi:A. COND(i ∈ J, Φ(i, f(i)), w(i))) = Y} = " +
			"indexed_functions(J, z, λi:A. {x:B | x ∈ X(i) ∧ Φ(i, x) = Y(i)})",
	}, func(
		arg *Argument,
		J *Expr[Set[A]],
		z *Arrow[A, B],
		X *Arrow[A, Set[B]],
		w *Arrow[A, C],
		Φ *Arrow2[A, B, C],
		Y *Arrow[A, C],
		agrees Fact,
	) {
		fibres := arg.TermAs[Fun[A, Set[B]]]("λi:A. {x:B | x ∈ X(i) ∧ Φ(i, x) = Y(i)}")
		pointwise := arg.Have(
			"an indexed function is sent to Y exactly when each of its active coordinates is sent to that of Y",
			"∀f:(A → B). "+
				"    f ∈ "+
				"    {f:A → B | f ∈ indexed_functions(J, z, X) ∧ (λi:A. COND(i ∈ J, Φ(i, f(i)), w(i))) = Y} ⇔ "+
				"    f ∈ indexed_functions(J, z, λi:A. {x:B | x ∈ X(i) ∧ Φ(i, x) = Y(i)})",
			Derive(func(sub *Argument) {
				f := sub.FixAs[Fun[A, B]]("f")
				sub.Iff()
				sub.Forward(
					"an indexed function sent to Y has every active coordinate sent to that of Y",
					func(fwd *Argument, sent Fact) {
						parts := fwd.Conjuncts(
							sent,
							"f is an indexed function over the factors",
							"and the map sends it to Y")
						indexed, image := parts[0], parts[1]
						imageAt := fwd.Have(
							"at every index the image of f is the value of Y",
							"∀i:A. COND(i ∈ J, Φ(i, f(i)), w(i)) = Y(i)",
							fwd.ForEach(func(i *Expr[A]) Action { return By(Normalized, image) }))
						active := fwd.Have(
							"so an active coordinate is a point of its factor sent to the coordinate of Y",
							"∀i:A. i ∈ J ⇒ f(i) ∈ {x:B | x ∈ X(i) ∧ Φ(i, x) = Y(i)}",
							Derive(func(inner *Argument) {
								i := inner.FixAs[A]("i")
								inJ := inner.Assume()
								inner.Show(
									"at an active index the image is that of the coordinate",
									BySets(inJ, indexed, imageAt.At(i), IndexedFunctionsCoordinate.At(J, z, X, i, f)))
							}))
						inactive := fwd.Have(
							"and an inactive coordinate is the prescribed value",
							"∀i:A. i ∉ J ⇒ f(i) = z(i)",
							BySets(indexed, IndexedFunctionsInactive))
						fwd.Show(
							"the two clauses of an indexed function over the coordinate fibres",
							BySets(active, inactive, IndexedFunctionsDef.At(J, z, fibres)))
					})
				sub.Backward(
					"an indexed function over the coordinate fibres is sent to Y",
					func(bwd *Argument, picks Fact) {
						active := bwd.Have(
							"every active coordinate is a point of its factor sent to the coordinate of Y",
							"∀i:A. i ∈ J ⇒ f(i) ∈ X(i) ∧ Φ(i, f(i)) = Y(i)",
							Derive(func(inner *Argument) {
								i := inner.FixAs[A]("i")
								inJ := inner.Assume()
								inner.Show(
									"its coordinate over the fibres",
									BySets(inJ, picks, IndexedFunctionsCoordinate.At(J, z, fibres, i, f)))
							}))
						inactive := bwd.Have(
							"and an inactive coordinate is the prescribed value",
							"∀i:A. i ∉ J ⇒ f(i) = z(i)",
							BySets(picks, IndexedFunctionsInactive))
						indexed := bwd.Have(
							"so f is an indexed function over the factors",
							"f ∈ indexed_functions(J, z, X)",
							BySets(active, inactive, IndexedFunctionsDef.At(J, z, X)))
						imageAt := bwd.Have(
							"at every index the image of f is the value of Y, both being w off J",
							"∀i:A. COND(i ∈ J, Φ(i, f(i)), w(i)) = Y(i)",
							bwd.ForEach(func(i *Expr[A]) Action {
								return By(Normalized, active.At(i), agrees.At(i))
							}))
						image := bwd.Have(
							"so the map sends f to Y",
							"(λi:A. COND(i ∈ J, Φ(i, f(i)), w(i))) = Y",
							By(imageAt))
						bwd.Show(
							"an indexed function over the factors sent to Y",
							BySets(indexed, image))
					})
			}))
		arg.Show(
			"two sets with the same members are equal",
			By(
				pointwise,
				set_basic.Extension.At(
					arg.TermAs[Set[Fun[A, B]]](
						"{f:A → B | f ∈ indexed_functions(J, z, X) ∧ (λi:A. COND(i ∈ J, Φ(i, f(i)), w(i))) = Y}"),
					arg.TermAs[Set[Fun[A, B]]](
						"indexed_functions(J, z, λi:A. {x:B | x ∈ X(i) ∧ Φ(i, x) = Y(i)})"))))
	}),
})}
