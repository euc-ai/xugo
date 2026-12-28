package proof

import (
	"testing"
	"time"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/require"
)

// regroupedPackage is the leaf of a package of witnesses stated in one
// prefix and restated with the prefix in groups, a conjunct of the body
// stated again between them:
//
//	∃x y z. body(x, y, z)  ⊢  ∃x. F(x) ∧ (∃y z. body(x, y, z))
//	body(x, y, z) = F(x) ∧ Q(x, y, z) ∧ ⋀ₖ R(cₖ, x, y, S(λv. ∃w. T(cₖ, z, v, w)))
//
// The two are one statement up to the normal form: the inner ∃ rises over
// the conjunction and F(x) is a conjunct of the body already. The body
// is one term in the hypothesis and in the goal, so the conditioning
// stage denotes it, as it denotes the body of a large abbreviation; its
// block of n clauses holds a quantifier nested inside an atom each. F, Q,
// R, S and T are free variables of the leaf, and the cₖ distinct points,
// cₖ = s(cₖ₋₁) from a free point under a free map s, so no two clauses
// are one term and the leaf has seven free variables whatever n is.
func regroupedPackage(n int) Prop {
	ind := TypeInd
	b := core.TypeBool()
	fun := func(ts ...core.HolType) core.HolType {
		r := ts[len(ts)-1]
		for i := len(ts) - 2; i >= 0; i-- {
			r = core.MakeFun(ts[i], r)
		}
		return r
	}
	F := ext.Var("F", fun(ind, b))
	Q := ext.Var("Q", fun(ind, ind, ind, b))
	R := ext.Var("R", fun(ind, ind, ind, ind, b))
	S := ext.Var("S", fun(fun(ind, b), ind))
	T := ext.Var("T", fun(ind, ind, ind, ind, b))
	x, y, z, v, w := ext.Var("x", ind), ext.Var("y", ind), ext.Var("z", ind), ext.Var("v", ind), ext.Var("w", ind)
	next := ext.Var("s", fun(ind, ind))
	points := make([]*ext.TermWrapper, n)
	points[0] = ext.Var("c", ind)
	for k := 1; k < n; k++ {
		points[k] = next.Apply(points[k-1])
	}
	var block *ext.TermWrapper
	for k := n - 1; k >= 0; k-- {
		c := points[k]
		inner := v.To(ext.Exists(w)(T.Apply(c, z, v, w)))
		clause := R.Apply(c, x, y, S.Apply(inner))
		if block == nil {
			block = clause
		} else {
			block = clause.And(block)
		}
	}
	body := F.Apply(x).And(Q.Apply(x, y, z).And(block))
	hyp := ext.Exists(x)(ext.Exists(y)(ext.Exists(z)(body)))
	goal := ext.Exists(x)(F.Apply(x).And(ext.Exists(y)(ext.Exists(z)(body))))
	return prop.MakeProp(goal.Core(), hyp.Core())
}

// TestByLadder_AStatedTwiceLeafIsHandedToNoCloser: the By that restates a
// package of witnesses with its prefix in groups, over a body the
// conditioning stage denotes. The denotation names the body the two
// statements share, so the conjunct the goal states between its groups
// is outside the name there and inside the name's definition in the
// fact: the leaf holds one statement twice no more, and a closer handed
// it would build the CNF of the definition — the denoting stage's rounds
// over the block and then the distribution — which a live run's refuter
// budget cuts and a strict replay has no clock to cut. The keyless
// probe's closer asks the identity of the leaf as it was before the
// stage's steps first, so the By closes at that probe, live and under a
// strict replay by the same route, with no key and no plan.
//
// Each row says which earlier leaf holds the identity, and each closes
// with no CNF built for any leaf: the env keeps the tail of every
// statement a closer's prelude has clausified (CNFNormalizeCache.Tail),
// so an empty table says no rung's closer clausified a leaf. Without the
// ask, the first three rows close at the bare rung once the keyless
// probe's closer has clausified the denoted leaf, and the last two by a
// search and its certificate.
func TestByLadder_AStatedTwiceLeafIsHandedToNoCloser(t *testing.T) {
	pack := regroupedPackage(8)
	fact, restated := pack.Hyp(0), pack.Conclusion()
	p := ext.Var("p", TypeInd)
	G := ext.Var("G", core.MakeFun(TypeInd, core.TypeBool()))
	held := ext.Var("H", core.TypeBool())
	under := func(body core.Term) core.Term {
		return ext.ForAll(p)(G.Apply(p).Imply(body)).Core()
	}
	for _, row := range []struct {
		name string
		goal Prop
	}{
		// The leaf the round opens on is the leaf the stage denotes.
		{"the package regrouped", pack},
		{"the package regrouped, a block of 64 clauses", regroupedPackage(64)},
		// The strips fix p and move G(p) to the hypotheses, and the fact
		// is still the ∀: the leaf the round opened on holds the identity
		// and the stripped one does not, so the leaf is closed as its round
		// opens on it.
		{"under a binder and a guard", prop.MakeProp(under(restated), under(fact))},
		// The goal restates the fact once its antecedent is a hypothesis:
		// the identity is the stripped leaf's, before the denotation.
		{"behind an antecedent", prop.MakeProp(held.Imply(restated).Core(), fact)},
		// The first conjunct is closed by assumption, and the package is
		// the leaf the next round opens on.
		{"the second conjunct of the goal", prop.MakeProp(held.And(restated).Core(), held.Core(), fact)},
	} {
		t.Run(row.name, func(t *testing.T) {
			st := NewMemoryCNFStore()
			for _, strict := range []bool{false, true} {
				env := makeStepTestEnv()
				env.ProofService.CNFStore = st
				env.RequireCNFCacheHit = strict
				closed, route := byRouteUntil(t, env, row.goal, time.Minute)
				require.True(t, closed, "strict replay: %v", strict)
				require.Contains(t, route, statedTwiceEarlierRoute, "strict replay: %v", strict)
				require.Zero(t, env.CnfNormalizeCache.Tail.Size(), "no closer clausified a statement (strict replay: %v)", strict)
			}
			require.Empty(t, st.Proofs(), "no certificate")
			require.Empty(t, st.Plans(), "no plan")
		})
	}
}

// TestByLadder_AnIdentityTheDenotationKeepsClosesOnTheDenotedLeaf: a
// restatement whose two spellings differ outside the body they share —
// the witnesses in another order — is one statement twice before the
// stage denotes the body and after. The By as written closes it on the
// denoted leaf, where the body is an atom and the normal forms are
// small, and the leaf as it was before the stage is not asked: the ask
// comes after the By as written has failed to close, so a By that closes
// without it closes by the proof it had.
func TestByLadder_AnIdentityTheDenotationKeepsClosesOnTheDenotedLeaf(t *testing.T) {
	pack := regroupedPackage(8)
	fact := pack.Hyp(0)
	// The fact's body under its witnesses in the reverse order.
	var witnesses []core.VarTerm
	body := fact
	for abs := ext.MatchesEXISTS(body); !abs.IsZero(); abs = ext.MatchesEXISTS(body) {
		witnesses = append(witnesses, abs.Var())
		body = abs.Body()
	}
	require.Len(t, witnesses, 3)
	reordered := ext.WrapTerm(body)
	for _, w := range witnesses {
		reordered = ext.Exists(w)(reordered)
	}
	goal := prop.MakeProp(reordered.Core(), fact)

	st := NewMemoryCNFStore()
	for _, strict := range []bool{false, true} {
		env := makeStepTestEnv()
		env.ProofService.CNFStore = st
		env.RequireCNFCacheHit = strict
		closed, route := byRouteUntil(t, env, goal, time.Minute)
		require.True(t, closed, "strict replay: %v", strict)
		require.Contains(t, route, statedTwiceRoute, "strict replay: %v", strict)
		require.NotContains(t, route, statedTwiceEarlierRoute, "the leaf before the stage is not asked (strict replay: %v)", strict)
		require.Zero(t, env.CnfNormalizeCache.Tail.Size(), "no closer clausified a statement (strict replay: %v)", strict)
	}
	require.Empty(t, st.Proofs(), "no certificate")
	require.Empty(t, st.Plans(), "no plan")
}
