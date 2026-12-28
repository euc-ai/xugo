package proof

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/require"
)

// TestByLadder_TellsTheEnvsWatch: an env's ByWatch is told of a By once,
// as its ladder starts, with the By's label, and told once that it has
// ended — for a By that closes and for one that fails alike. The ladders
// the By runs inside its own (the economy audit's probes) are not told
// apart from it.
func TestByLadder_TellsTheEnvsWatch(t *testing.T) {
	watched := func(env *ProverEnv) (labels *[]string, ended *int) {
		labels, ended = new([]string), new(int)
		env.ByWatch = func(label string) func() {
			*labels = append(*labels, label)
			return func() { *ended++ }
		}
		return labels, ended
	}

	t.Run("a By that closes", func(t *testing.T) {
		// The recorder's env, and a By with a shape element the economy
		// audit probes: the audit runs the ladder again without it.
		var findings []string
		env := auditEnv(t, newGroundByStore(), &findings)
		labels, ended := watched(env)
		goal := groundFixture(t)
		spec := residentSpec(goal)
		spec.Shapes = []ByShape{Normalized}
		n := CreateGoalStack(goal)
		require.True(t, ApplyByStep(n, env, t.Context(), spec) && n.Proved())
		require.NotEmpty(t, findings, "fixture: the audit probed the By")
		require.Len(t, *labels, 1, "told once of the By")
		require.Contains(t, (*labels)[0], "By(")
		require.Equal(t, 1, *ended, "and once that it ended")
	})

	t.Run("a By that fails", func(t *testing.T) {
		env := makeStepTestEnv()
		env.ProofService.CNFStore = NewMemoryCNFStore()
		labels, ended := watched(env)
		// Q ⊢ P for two unrelated atoms: no rung closes it.
		goal := prop.MakeProp(ext.Var("P", core.TypeBool()).Core(), ext.Var("Q", core.TypeBool()).Core())
		func() {
			defer func() { require.NotNil(t, recover(), "the By fails") }()
			ApplyByStep(CreateGoalStack(goal), env, t.Context(), guardedBySpec(goal))
		}()
		require.Len(t, *labels, 1)
		require.Equal(t, 1, *ended, "a By that fails has ended")
	})
}
