package list

import (
	. "github.com/euc-ai/xugo/library/authoring"
	cm "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	na "github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// RepeatedConcatenation — repeating a word scales its length, introduces
// no new letters, and commutes with applying a map to every letter.
var RepeatedConcatenation = repeatedConcatenationThm{family.Add(registry.ProofEntry{
	Name: "RepeatedConcatenation",
	Key:  "prop_1322df505af7f4d5",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "repA", Text: "λn:num. monoid_pow⟨A:list(A)⟩(list_append⟨A:A⟩,nil⟨A:A⟩,l,n)"},
		{Name: "repB", Text: "λn:num. monoid_pow⟨A:list(B)⟩(list_append⟨A:B⟩,nil⟨A:B⟩,list_map(f,l),n)"},
	}, Binders: "∀f:(A→B). ∀l:list(A). ∀n:num.",
		Conclusion: "list_length(«repA»(n))=list_length(l)*n ∧ " +
			"(∀x:A. list_member(x,«repA»(n)) ⇒ list_member(x,l)) ∧ " +
			"list_map(f,«repA»(n))=«repB»(n)",
	}, func(a *Argument, f *Arrow[A, B], l *Expr[List[A]]) {
		a.Induct("n")
		a.Base(
			"the empty repetition has zero length, no letters and empty image",
			Simp(
				Fwd(cm.MonoidPowDef.Inst[List[A]]()),
				Fwd(cm.MonoidPowDef.Inst[List[B]]()),
				Fwd(ListLengthDef),
				Fwd(ListMemberDef),
				Fwd(ListMapDef),
				Fwd(na.MulZero)),
			Basic())
		a.Step(
			"add the original word once at the front",
			func(b *Argument, ih Fact) {
				b.StepArgs("n")
				rep := b.TermAs[List[A]]("«repA»(n)")
				n := b.TermAs[Nat]("n")
				laws := b.Conjuncts(
					ih,
					"the shorter repetition has the claimed length",
					"all its letters occur in the original word",
					"its image repeats the mapped word")
				b.Do(Simp(
					Fwd(cm.MonoidPowDef.Inst[List[A]]()),
					Fwd(cm.MonoidPowDef.Inst[List[B]]()),
					Fwd(LengthAppend),
					Fwd(MemberAppend),
					Fwd(MapAppend)))
				len := b.Have(
					"another copy adds the original length",
					"list_length(l)+list_length(«repA»(n))=list_length(l)*suc(n)",
					ByArith(laws[0], na.MulSuc.At(b.TermAs[Nat]("list_length(l)"), n)))
				b.Show(
					"the head copy preserves membership and its image is the head image",
					By(len, laws[1], laws[2]))
				_ = rep
			})
	}),
})}
