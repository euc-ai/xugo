package linear_independence

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// BilinearMapsAgreeOnGenerators — linearity in one argument at a time extends
// equality on a product of generating sets to equality on the whole product.
var BilinearMapsAgreeOnGenerators = bilinearMapsAgreeOnGeneratorsThm{family.Add(registry.ProofEntry{
	Name: "BilinearMapsAgreeOnGenerators",
	Key:  "prop_273a6d800323eec4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A,B). " +
			"∀N:module_ops(A,C). " +
			"∀W:module_ops(A,D). " +
			"∀E:set(B). " +
			"∀F:set(C). " +
			"∀h g:(B → C → D). " +
			"∀x:B. " +
			"∀y:C.",
		Hypotheses: []string{
			"bilinear_map(R,M,N,W,h)",
			"bilinear_map(R,M,N,W,g)",
			"E ⊆ M.carrier",
			"F ⊆ N.carrier",
			"module_span(R,M,E)=M.carrier",
			"module_span(R,N,F)=N.carrier",
			"∀e:B. ∀f:C. e ∈ E ∧ f ∈ F ⇒ h(e,f)=g(e,f)",
			"x ∈ M.carrier",
			"y ∈ N.carrier",
		},
		Conclusion: "h(x,y)=g(x,y)",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		M *Expr[module_record.ModuleOps[A, B]],
		N *Expr[module_record.ModuleOps[A, C]],
		W *Expr[module_record.ModuleOps[A, D]],
		E *Expr[Set[B]],
		F *Expr[Set[C]],
		h, g *Arrow[B, Fun[C, D]],
		x *Expr[B],
		y *Expr[C],
		bh, bg, eIn, fIn, spanE, spanF, agree, xIn, yIn Fact,
	) {
		lH := a.Unfolded(bh, module_homomorphism.BilinearMapDef)
		lG := a.Unfolded(bg, module_homomorphism.BilinearMapDef)
		row := a.Have(
			"left multiplication by each generator agrees at y",
			"∀e:B. e ∈ E ⇒ h(e,y)=g(e,y)",
			Derive(func(b *Argument) {
				e := b.FixAs[B]("e")
				member := b.Assume()
				arg := b.Have(
					"the left generator lies in its module",
					"e ∈ M.carrier",
					BySets(eIn, member))
				valid := b.Have(
					"both slices are linear in the second argument",
					"module_homomorphism(R,N,W,h(e)) ∧ module_homomorphism(R,N,W,g(e))",
					By(arg, lH, lG))
				same := b.Have(
					"the two slices agree on the right generators",
					"∀f:C. f ∈ F ⇒ h(e,f)=g(e,f)",
					By(member, agree.At(e)))
				b.Show(
					"linearity extends equality to the span of F",
					By(
						spanF,
						yIn,
						valid,
						fIn,
						same,
						HomAgreeOnSpan.At(R, N, W, b.TermAs[Fun[C, D]]("h(e)"), b.TermAs[Fun[C, D]]("g(e)"), F, y)))
			}))
		column := a.Have(
			"the slices at y are linear in the first argument",
			"module_homomorphism(R,M,W,λz:B. h(z,y)) ∧ module_homomorphism(R,M,W,λz:B. g(z,y))",
			By(yIn, lH, lG))
		a.Show(
			"linearity extends equality to the span of E",
			By(
				spanE,
				xIn,
				column,
				eIn,
				row,
				HomAgreeOnSpan.At(
					R, M, W, a.TermAs[Fun[B, D]]("λz:B. h(z,y)"), a.TermAs[Fun[B, D]]("λz:B. g(z,y)"), E, x)))
	}),
})}
