package ring_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/registry"
)

// ListFactorProduct — a ring map carries a product of indexed factors
// to the product of their specified images, including the empty product.
var ListFactorProduct = listFactorProductThm{family.Add(registry.ProofEntry{
	Name: "ListFactorProduct", Key: "prop_6c68133a8d0776af",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "product", Text: "λs:list(C). list_fold(λi:C. λz:A. R.mul(p(i),z),s,R.one)"},
		{Name: "values", Text: "λs:list(C). list_fold(λi:C. λz:B. T.mul(q(i),z),s,T.one)"},
	}, Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A→B). ∀p:(C→A). ∀q:(C→B). ∀l:list(C).",
		Hypotheses: []string{
			"ring_homomorphism(R,T,f)",
			"∀i:C. list_member(i,l) ⇒ p(i)∈R.carrier ∧ f(p(i))=q(i)",
		},
		Conclusion: "«product»(l)∈R.carrier ∧ f(«product»(l))=«values»(l)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[RingOps[B]],
		f *Arrow[A, B],
		p *Arrow[C, A],
		q *Arrow[C, B],
	) {
		a.Induct("l")
		a.Base(
			"a ring map carries the empty product to one",
			Simp(Fwd(list.ListFoldDef)),
			By(Source.At(R, T, f), cr.OneIn.At(R), MapOne.At(R, T, f)))
		a.Step(
			"multiply the mapped tail by the specified head",
			func(b *Argument, ih Fact) {
				b.StepArgs("h", "t")
				b.Do(Simp(Fwd(list.ListFoldDef), Fwd(list.ListMemberDef)))
				input := b.Assume()
				head := b.TermAs[A]("p(h)")
				tail := b.TermAs[A]("«product»(t)")
				closed := b.Have(
					"the head has its prescribed image and the tail product has its prescribed image",
					"p(h)∈R.carrier ∧ f(p(h))=q(h) ∧ «product»(t)∈R.carrier ∧ f(«product»(t))=«values»(t)",
					By(input, ih))
				b.Show(
					"use multiplicativity at these two carrier elements",
					By(input, closed, Source.At(R, T, f), cr.MulIn.At(R, head, tail), MapMul.At(R, T, f, head, tail)))
			})
	}),
})}
