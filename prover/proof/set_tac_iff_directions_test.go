// set_tac_iff_directions_test.go — the set driver closes an equivalence
// by its two directions. Its terminal hands the refuter each direction
// of a residual `∀x̄. A ⇔ B` as a leaf of its own, where the keyless
// closes (assumption, the apply rung) leave the residual open.
//
// The fixture is an equation between two images of one set, the
// equation of `{f(x) | x ∈ s} = {g(x) | x ∈ s}` read pointwise, with the
// maps agreeing on s. At a family of sets — f and g with sets for values
// — the equivalence negated clausifies to a cross product of the two
// sides' clauses, every product clause divisible, and the refuter's
// split on each made a certificate of 0.3 to 18 MB over a dozen
// searches; each direction closes with no split.

package proof

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/require"
	"google.golang.org/protobuf/proto"
)

// imagesAgreeFixture is
//
//	∀x. s(x) ⇒ f(x) = g(x)  ⊢  ∀X. (∃x. s(x) ∧ X = f(x)) ⇔ (∃x. s(x) ∧ X = g(x))
//
// with f, g : A → elem.
func imagesAgreeFixture(elem core.HolType) Prop {
	a := core.TypeA()
	s := ext.Var("s", core.MakeFun(a, core.TypeBool()))
	f := ext.Var("f", core.MakeFun(a, elem))
	g := ext.Var("g", core.MakeFun(a, elem))
	x := ext.Var("x", a)
	X := ext.Var("X", elem)
	agree := ext.ForAll(x)(s.Apply(x).Imply(f.Apply(x).Eq(g.Apply(x))))
	image := func(h *ext.TermWrapper) *ext.TermWrapper {
		return ext.Exists(x)(s.Apply(x).And(X.Eq(h.Apply(x))))
	}
	return prop.MakeProp(ext.ForAll(X)(image(f).Eq(image(g))).Core(), agree.Core())
}

// familyOfSets is the element type of a family of sets: sets of A.
func familyOfSets() core.HolType { return core.MakeFun(core.TypeA(), core.TypeBool()) }

// recordSetTac closes goal by the membership driver live and returns the
// store its refutes wrote.
func recordSetTac(t *testing.T, goal Prop) *MemoryCNFStore {
	t.Helper()
	st := NewMemoryCNFStore()
	env := makeStepTestEnv()
	env.ProofService.CNFStore = st
	n := CreateGoalStack(goal)
	require.True(t, ApplySetTacMode(n, env, t.Context(), DefaultSetTacConsts(), SetTacMode_SET_TAC_MEMBERSHIP, nil),
		"the driver closes live")
	require.True(t, n.Proved())
	return st
}

// TestSetTacIff_AnEquivalenceClosesByItsDirections: every certificate
// the close records is a direction's — none concludes an equivalence —
// and each is small, at a family of sets and at a plain element type.
func TestSetTacIff_AnEquivalenceClosesByItsDirections(t *testing.T) {
	t.Run("family of sets", func(t *testing.T) { requireDirectionCertificates(t, familyOfSets()) })
	t.Run("plain elements", func(t *testing.T) { requireDirectionCertificates(t, core.TypeA()) })
}

func requireDirectionCertificates(t *testing.T, elem core.HolType) {
	st := recordSetTac(t, imagesAgreeFixture(elem))
	require.NotEmpty(t, st.Proofs())
	env := makeStepTestEnv()
	for key, cert := range st.Proofs() {
		stored, _ := ext.NewPoolReader(cert.Pool, env.ProofService.LoadConstMeta).Prop(cert.Goal)
		require.NotNil(t, stored)
		_, body := ext.DecomposesFORALL(stored.Conclusion())
		_, _, iff := ext.MatchesIFF(body)
		require.False(t, iff, "certificate %s refutes the equivalence whole: %s", key, ext.PrintTerm(stored.Conclusion()))
		require.Less(t, proto.Size(cert), 16<<10, "certificate %s", key)
	}
}

// TestSetTacIff_TheDirectionsReplay: a strict replay closes on the
// directions' certificates.
func TestSetTacIff_TheDirectionsReplay(t *testing.T) {
	goal := imagesAgreeFixture(familyOfSets())
	st := &askCountingStore{MemoryCNFStore: copyOfStore(recordSetTac(t, goal))}
	n := CreateGoalStack(goal)
	require.True(t, ApplySetTacMode(n, strictReplayOn(t, st), t.Context(), DefaultSetTacConsts(), SetTacMode_SET_TAC_MEMBERSHIP, nil))
	require.True(t, n.Proved())
	require.Positive(t, st.asked)
}
