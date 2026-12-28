package prop

import (
	"fmt"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/stretchr/testify/require"
)

// TestDeepRewriteKeepingAnswersANodeOnce: a deep rewrite over a kept memo
// answers what DeepRewrite answers, and a node it answered in one call —
// here the chain two conjunctions share, under a last conjunct that
// differs — is not entered in the next.
func TestDeepRewriteKeepingAnswersANodeOnce(t *testing.T) {
	P := Var("P", MakeFun(TypeA, TypeBool))
	atom := func(i int) *ext.TermWrapper { return P.Apply(Var(core.TermName(fmt.Sprintf("x%d", i)), TypeA)) }
	shared := atom(0)
	for i := 1; i < 19; i++ {
		shared = shared.And(atom(i))
	}
	last := atom(19)
	first := shared.And(Not(Not(last)))
	second := shared.And(Not(Not(Not(Not(last)))))

	sharedNodes := map[Term]bool{}
	for s := range ext.SubTerms(shared.Core()) {
		sharedNodes[s] = true
	}
	var entered []Term
	counting := func(s Term) *PropWrapper {
		entered = append(entered, s)
		return DoubleNegRewrite(s)
	}
	kept := DeepRewriteKeeping(&ext.PtrMemo[*PropWrapper]{}, counting)
	plain := DeepRewrite(DoubleNegRewrite)

	w := kept(first.Core())
	require.True(t, Rhs(w).Equals(Rhs(plain(first.Core()))))
	require.NotEmpty(t, entered)

	entered = nil
	w = kept(second.Core())
	require.True(t, Rhs(w).Equals(Rhs(plain(second.Core()))))
	require.NotEmpty(t, entered)
	for _, s := range entered {
		if _, ok := s.Core().(VarTerm); ok {
			continue
		}
		if _, ok := s.Core().(ConstTerm); ok {
			continue
		}
		require.False(t, sharedNodes[s], "the chain the two terms share was entered again at %s", ext.PrintTerm(s))
	}
}

// nestedQuantifierBlock is a hypothesis of the shape the denoting stage
// takes out one nested quantifier a round of: ∀i. G(i) ⇒ ∃x. Q(i, x) ∧
// ∃u. ⋀ₖ R(cₖ, i, u, S(λy. ∃z. T(cₖ, i, u, y, z))).
func nestedQuantifierBlock(n int) Term {
	ind := TypeInd
	b := TypeBool
	G := Var("G", MakeFun(ind, b))
	Q := Var("Q", MakeFun(ind, ind, b))
	R := Var("R", MakeFun(ind, ind, ind, ind, b))
	S := Var("S", MakeFun(MakeFun(ind, b), ind))
	T := Var("T", MakeFun(ind, ind, ind, ind, ind, b))
	i, x, y, z, u := Var("i", ind), Var("x", ind), Var("y", ind), Var("z", ind), Var("u", ind)
	var block *ext.TermWrapper
	for k := n - 1; k >= 0; k-- {
		c := Var(core.TermName(fmt.Sprintf("c%d", k)), ind)
		clause := R.Apply(c, i, u, S.Apply(y.To(Exists(z)(T.Apply(c, i, u, y, z)))))
		if block == nil {
			block = clause
		} else {
			block = clause.And(block)
		}
	}
	return ForAll(i)(G.Apply(i).Imply(Exists(x)(Q.Apply(i, x).And(Exists(u)(block))))).Core()
}

// TestNormalizeRewriteWorkflowKeepingAnswersAsTheWorkflow: over the
// rounds of a denoting stage — the first nested quantifier denoted, the
// term normalized again — the workflow over kept memos answers the term
// NormalizeRewriteWorkflow answers, names included, at every round.
func TestNormalizeRewriteWorkflowKeepingAnswersAsTheWorkflow(t *testing.T) {
	kept := NormalizeRewriteWorkflowKeeping()
	term := nestedQuantifierBlock(5)
	if w := NormalizeRewriteWorkflow(term); w != nil {
		term = Rhs(w)
	}
	rounds := 0
	for {
		s := ext.InsideQuantifierBoolOp(term)
		if s == nil {
			break
		}
		denoted := Rhs(ExistsDenoteRewrite(s)(term))
		plain, over := NormalizeRewriteWorkflow(denoted), kept(denoted)
		require.Equal(t, plain == nil, over == nil)
		if plain == nil {
			break
		}
		require.True(t, Rhs(plain).Equals(Rhs(over)), "round %d", rounds)
		term = Rhs(over)
		rounds++
	}
	require.GreaterOrEqual(t, rounds, 5, "each nested quantifier takes a round")
	require.Nil(t, kept(term))
}
