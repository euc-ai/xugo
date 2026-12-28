package prop

import (
	"fmt"
	"testing"
	"time"

	"github.com/euc-ai/xugo/ext"
	"github.com/stretchr/testify/require"
)

// shadowedPrefixStatement is ∀x₀…xₙ₋₁. Q(x₀, F) ∨ … ∨ Q(xₙ₋₁, F), F a
// closed chain of n clauses ∃xⱼ. R(xⱼ, c): every binder below the prefix
// binds one of the prefix's own names again, as an abbreviation's
// binders do under the ∀s of the statement that reads it.
func shadowedPrefixStatement(n int) (Term, ext.VarList) {
	Q := Var("Q", MakeFun(TypeA, TypeBool, TypeBool))
	R := Var("R", MakeFun(TypeA, TypeA, TypeBool))
	c := Var("c", TypeA)
	var vars ext.VarList
	var binders, clauses, atoms []Term
	for i := range n {
		x := Var(ext.TermName(fmt.Sprintf("x%d", i)), TypeA).AssertVar()
		vars.Add(x)
		binders = append(binders, x)
		clauses = append(clauses, Exists(x)(R.Apply(x, c)))
	}
	filler := Or(clauses...)
	for i := range n {
		atoms = append(atoms, Q.Apply(vars.Ind(i), filler))
	}
	return ForAll(binders...)(Or(atoms...)), vars
}

// TestRestoreEntersOnlyTheBindersItRenames holds the cost of the De
// Bruijn restoration on a prefix of 80 binders over a body whose binders
// shadow the prefix: the restoration renames one prefix binder a call
// and each call costs the path to that binder. A walk of the whole term
// at every rescan above the binder, renaming each shadowing binder on
// the way and dropping the renaming, takes 100 s on this statement where
// the restoration takes under one. The watchdog fails this test rather
// than letting `go test` hit its global timeout.
func TestRestoreEntersOnlyTheBindersItRenames(t *testing.T) {
	stated, vars := shadowedPrefixStatement(80)
	working := stated.DeBruijn(1 + vars.Size())
	done := make(chan *PropWrapper, 1)
	start := time.Now()
	go func() { done <- restoreDisjunctDeBruijnVars(Refl(working), vars) }()
	select {
	case w := <-done:
		t.Logf("restored %d binders over %d nodes in %v", vars.Size(), stated.Size(), time.Since(start))
		require.True(t, Rhs(w).Equals(stated), "the restoration gives the statement back, names included")
	case <-time.After(30 * time.Second):
		t.Fatal("the restoration of 80 binders exceeded 30s: the binder rename walks subterms that bind nothing it renames")
	}
}

// TestNormalizeComputesEachCanonicalFormOnce: one run of the pipeline on
// a closed statement that is not yet normal asks the pre-CNF fixpoint of
// the conclusion as given and of the conclusion its stages rewrote, and
// the canonical disjunctive form is computed once for each term the two
// asks and their confirming passes reach.
func TestNormalizeComputesEachCanonicalFormOnce(t *testing.T) {
	x := Var("x", TypeA).AssertVar()
	y := Var("y", TypeA).AssertVar()
	P := Var("P", MakeFun(TypeA, TypeA, TypeBool))
	Q := Var("Q", MakeFun(TypeA, TypeBool))
	stated := MakeProp(ForAll(Q, P, y, x)(Q.Apply(y).Imply(P.Apply(y, x).Or(Q.Apply(x)))))

	var asked []Term
	counting := func(t Term) *PropWrapper {
		asked = append(asked, t)
		return DisjunctNormalizeRewrite(t)
	}
	counted, _ := normalizeUncachedWith(stated,
		normalizeRewrites{simplify: disjunctConclSimplifyRewrite, disjunct: counting})

	plain, _ := Normalize(stated)
	require.True(t, counted.Conclusion().Equals(plain.Conclusion()))
	require.NotEmpty(t, asked)
	for i, a := range asked {
		for _, b := range asked[:i] {
			require.False(t, a.Equals(b), "the canonical form of one term was computed twice in one run")
		}
	}
}
