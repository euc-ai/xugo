package int_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/registry"
)

// IntProductSing — a product over a single index is its one factor: the fold law of a singleton,
// read at ℤ's multiplication.
var IntProductSing = intProductSingThm{family.Add(registry.ProofEntry{
	Name: "IntProductSing",
	Key:  "prop_40787fcf2172629e",
	Build: family.Theorem("∀f:(A → int). ∀x:A. Π_{v∈{x}} f(v) = f(x)",
		func(a *Argument, f *Arrow[A, Int], x *Expr[A]) {
			a.Show(
				"the fold over a singleton, at ℤ's multiplication",
				Unfold(IntProductDef),
				By(int_ring.MonoidalMul, monoidal.Sing.At(a.TermAs[Op[Int]]("int_mul"), f, x)))
		}),
})}
