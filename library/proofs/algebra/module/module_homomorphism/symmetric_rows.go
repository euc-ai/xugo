package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// SymmetricLinearRows — a symmetric pairing with linear rows also has
// linear columns, hence is bilinear.
var SymmetricLinearRows = symmetricLinearRowsThm{family.Add(registry.ProofEntry{
	Name: "SymmetricLinearRows",
	Key:  "prop_8ba0a48dcfdc67da",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A,B). ∀N:module_ops(A,C). ∀f:(B → B → C).",
		Hypotheses: []string{
			"∀x:B. x ∈ M.carrier ⇒ module_homomorphism(R,M,N,f(x))",
			"∀x y:B. x ∈ M.carrier ∧ y ∈ M.carrier ⇒ f(x,y)=f(y,x)",
		},
		Conclusion: "bilinear_map(R,M,M,N,f)",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		M *Expr[module_record.ModuleOps[A, B]],
		N *Expr[module_record.ModuleOps[A, C]],
		f *Arrow[B, Fun[B, C]],
		rows, sym Fact,
	) {
		columns := a.Have(
			"each column agrees with the corresponding row",
			"∀x:B. x ∈ M.carrier ⇒ module_homomorphism(R,M,N,λy:B. f(y,x))",
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				h := b.Assume()
				same := b.Have(
					"the row and column agree on every vector",
					"∀y:B. y ∈ M.carrier ⇒ f(x,y)=f(y,x)",
					By(h, sym.At(x)))
				b.Show(
					"agreement on the carrier preserves linearity",
					By(
						h,
						rows.At(x),
						same,
						HomCongruence.At(R, M, N, b.TermAs[Fun[B, C]]("f(x)"), b.TermAs[Fun[B, C]]("λy:B. f(y,x)"))))
			}))
		a.Show(
			"linearity in each variable is bilinearity",
			By(rows, columns, BilinearMapDef.At(R, M, M, N, f)))
	}),
})}
