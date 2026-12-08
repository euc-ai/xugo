// function_iterate.go — the n-th iterate of a map: the map applied n
// times, by recursion on n, at a point, the laws by which iterates add
// and multiply, and the fixed points every iterate keeps.

package nat_arith

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// FunctionIterate — `function_iterate(f, n, x)`: f applied n times to x,
// by recursion on n, at a point. The zeroth iterate returns the point,
// and each further iterate applies f once more, to the value of the
// others.
var FunctionIterate = functionIterateThm{family.Define(registry.DefEntry{
	Name:  "FunctionIterate",
	Key:   "prop_3d9e038d7f712524",
	Const: "function_iterate",
	Type:  "(A → A) → num → A → A",
	Equations: []string{
		"∀f:(A → A). ∀x:A. function_iterate(f, 0, x) = x",
		"∀f:(A → A). ∀n:num. ∀x:A. function_iterate(f, suc(n), x) = f(function_iterate(f, n, x))",
	},
})}

// FunctionIterateZero — FunctionIterate's zero clause: the zeroth
// iterate of a map fixes every point.
var FunctionIterateZero = functionIterateZeroThm{family.Add(registry.ProofEntry{
	Name: "FunctionIterateZero",
	Key:  "prop_753e655453523f4c",
	Build: family.Theorem("∀f:(A → A). ∀x:A. function_iterate(f, 0, x) = x",
		func(a *Argument, f *Arrow[A, A], x *Expr[A]) {
			a.Do(Simp(Fwd(FunctionIterate)), Refl())
		}),
})}

// FunctionIterateSuc — FunctionIterate's successor clause: one more
// iteration applies the map once more, to the value of the others.
var FunctionIterateSuc = functionIterateSucThm{family.Add(registry.ProofEntry{
	Name: "FunctionIterateSuc",
	Key:  "prop_2727b4982808c495",
	Build: family.Theorem(
		"∀f:(A → A). ∀n:num. ∀x:A. function_iterate(f, suc(n), x) = f(function_iterate(f, n, x))",
		func(a *Argument, f *Arrow[A, A], n *Expr[Nat], x *Expr[A]) {
			a.Do(Simp(Fwd(FunctionIterate)), Refl())
		}),
})}

// FunctionIterateAdd — iterating a map n + m times is iterating it m times
// and then n times: by induction on n, each successor in the first block
// applying the map once more on both sides.
var FunctionIterateAdd = functionIterateAddThm{family.Add(registry.ProofEntry{
	Name: "FunctionIterateAdd",
	Key:  "prop_7ab8d4a06a05f1eb",
	Build: family.Theorem(
		"∀f:(A → A). ∀n m:num. ∀x:A. "+
			"    function_iterate(f, n + m, x) = function_iterate(f, n, function_iterate(f, m, x))",
		func(a *Argument, f *Arrow[A, A], n, m *Expr[Nat], x *Expr[A]) {
			a.Induct(n)
			a.Base(
				"an empty first block leaves the m-th iterate",
				Simp(Fwd(AddLeftZeroClause), Fwd(FunctionIterateZero)),
				Refl())
			a.Step(
				"one more step in the first block is one more application of the map on both sides",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(AddLeftSucClause), Fwd(FunctionIterateSuc)), ih.Rw(), Basic())
				})
		}),
})}

// FunctionIterateSucInner — one more iteration may apply the map first:
// n + 1 iterations are one iteration followed by n (FunctionIterateAdd).
var FunctionIterateSucInner = functionIterateSucInnerThm{family.Add(registry.ProofEntry{
	Name: "FunctionIterateSucInner",
	Key:  "prop_4a9681a16544e8bb",
	Build: family.Theorem(
		"∀f:(A → A). ∀n:num. ∀x:A. function_iterate(f, suc(n), x) = function_iterate(f, n, f(x))",
		func(a *Argument, f *Arrow[A, A], n *Expr[Nat], x *Expr[A]) {
			a.Show(
				"n + 1 iterations are one followed by n",
				By(
					FunctionIterateAdd.At(f, n, a.TermAs[Nat]("1"), x),
					FunctionIterateSuc.At(f, a.TermAs[Nat]("0"), x),
					FunctionIterateZero.At(f, x),
					Add1.At(n),
					OneIsSucZero))
		}),
})}

// FunctionIterateMul — iterating the n-th iterate of a map m times is
// iterating the map n · m times: by induction on m, each further block
// adding n iterations by FunctionIterateAdd.
var FunctionIterateMul = functionIterateMulThm{family.Add(registry.ProofEntry{
	Name: "FunctionIterateMul",
	Key:  "prop_8399a23378532fd7",
	Build: family.Theorem(
		"∀f:(A → A). ∀n m:num. ∀x:A. "+
			"    function_iterate(function_iterate(f, n), m, x) = function_iterate(f, n * m, x)",
		func(a *Argument, f *Arrow[A, A], n, m *Expr[Nat], x *Expr[A]) {
			a.Induct(m)
			a.Base(
				"no blocks are no iterations",
				Simp(Fwd(MulZero), Fwd(FunctionIterateZero)),
				Refl())
			a.Step(
				"one more block adds n iterations",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(FunctionIterateSuc), Fwd(MulSuc), Fwd(FunctionIterateAdd)), ih.Rw(), Basic())
				})
		}),
})}

// FunctionIterateFixedPoint — a fixed point of a map is fixed by every
// iterate of it: by induction on n, each further iteration applying the
// map to the fixed point once more.
var FunctionIterateFixedPoint = functionIterateFixedPointThm{family.Add(registry.ProofEntry{
	Name: "FunctionIterateFixedPoint",
	Key:  "prop_933177d720be87f0",
	Build: family.Theorem(Statement{
		Binders:    "∀f:(A → A). ∀x:A. ∀n:num.",
		Hypotheses: []string{"f(x) = x"},
		Conclusion: "function_iterate(f, n, x) = x",
	}, func(a *Argument, f *Arrow[A, A], x *Expr[A], n *Expr[Nat], fixed Fact) {
		a.Induct(n)
		a.Base(
			"the zeroth iterate fixes every point",
			By(FunctionIterateZero.At(f, x)))
		a.Step(
			"one more iteration applies the map to the fixed point",
			func(b *Argument, ih Fact) {
				b.Show(
					"the map fixes the value of the others",
					By(Normalized, FunctionIterateSuc.At(f, b.TermAs[Nat]("n"), x), ih, fixed))
			})
	}),
})}
