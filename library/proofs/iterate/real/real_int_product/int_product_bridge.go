package real_int_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// IntProductBridge — the real image of a finite integer product is the product
// of the real images of its factors: the embedding of the integers in the
// reals is a homomorphism of the multiplicative monoids, so it passes through
// the iterated product.
var IntProductBridge = intProductBridgeThm{family.Add(registry.ProofEntry{
	Name: "IntProductBridge",
	Key:  "prop_d4532887a96dcc52",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀f:(A → int).",
		Hypotheses: []string{
			"finite(S)",
		},
		Conclusion: "real_of_int(product(S, f)) = Π_{i∈S} real_of_int(f(i))",
	},
		func(a *Argument, S *Expr[Set[A]], f *Arrow[A, Int], finite Fact) {
			unit := a.Have(
				"the embedding sends the integer unit to the real unit",
				"real_of_int(neutral_elem(int_mul)) = neutral_elem(real_mul)",
				By(
					Normalized,
					int_ring.NeutralMul,
					real_ring.NeutralMul,
					At(real_int.OfNumBridge, a.TermAs[Nat]("1"))))
			a.Show(
				"read both products as iterated products, through which the embedding passes",
				Unfold(int_product.IntProductDef),
				Unfold(real_product.RealProductDef),
				By(
					finite,
					unit,
					At(
						monoidal.Homomorphic.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Int](), TypeBinder.BindC[Real]()),
						a.TermAs[Op[Int]]("int_mul"),
						a.TermAs[Op[Real]]("real_mul"),
						a.TermAs[Fun[Int, Real]]("real_of_int"),
						S,
						f),
					int_ring.MonoidalMul,
					real_ring.MonoidalMul,
					real_int.MulBridge))
		}),
})}
