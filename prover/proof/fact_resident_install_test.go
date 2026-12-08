package proof

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
)

// treeSize is the number of nodes of the goal tree under root.
func treeSize(root *GoalStackNode) int {
	n := 1
	for _, child := range root.Children() {
		n += treeSize(child)
	}
	return n
}

// A NAMED FACT A SECOND VERB OF THE SCOPE BRINGS IN IS THE HYPOTHESIS
// THE FIRST LEFT. A bare named fact is installed by the plain add of its
// stated form, which installs nothing where the leaf holds that form:
// the fact is then bound to the hypothesis, as Conjuncts binds a
// conjunct already resident, and no step is recorded for it. A law's
// reading listed in two premise groups of one scope, or after a
// Simplified of the same reading, is this.
func TestInstallFactResident_AFactAlreadyResidentIsBound(t *testing.T) {
	const goal = "(∀ψ:num. handClosed(ψ) ⇒ handAll(ψ, 1) ∧ handAll(ψ, 2)) ⇒ handAll(3, 1) ∧ handAll(3, 2)"
	env := func() (*Script, func() Fact) {
		ctx := witnessedCiteEnv()
		serveThm(ctx, "zz_closed_three", core.TestThm(ctx.MakePropText("handClosed(3)").Conclusion()))
		return ctx, func() Fact { return premiseFact(depName("zz_closed_three")) }
	}

	t.Run("listed in a second premise group", func(t *testing.T) {
		ctx, closed3 := env()
		sec := provesInHand(t, func() *GoalStackNode {
			return ctx.Theorem(goal, func(a *Argument, both Fact) {
				p := a.Conjuncts(GroupPremises(closed3(), both.At(a.Term("3"))), "all at 3,1", "all at 3,2")
				again := a.Conjuncts(GroupPremises(closed3(), both.At(a.Term("3"))), "again 1", "again 2")
				a.Show("done", By(p[0], again[1]))
			})
		})
		require.True(t, sec != nil && sec.Proved())
	})
	t.Run("no step is recorded for it", func(t *testing.T) {
		build := func(times int) *GoalStackNode {
			ctx, closed3 := env()
			return provesInHand(t, func() *GoalStackNode {
				return ctx.Theorem(goal, func(a *Argument, both Fact) {
					for range times {
						a.Simplified(closed3())
					}
					p := a.Conjuncts(GroupPremises(closed3(), both.At(a.Term("3"))), "all at 3,1", "all at 3,2")
					a.Show("done", By(p[0], p[1]))
				})
			})
		}
		once, thrice := build(1), build(3)
		require.True(t, once != nil && once.Proved() && thrice != nil && thrice.Proved())
		assert.Equal(t, treeSize(once), treeSize(thrice), "a fact brought in again adds no node to the tree")
	})
	t.Run("after a Simplified of the same fact", func(t *testing.T) {
		ctx, closed3 := env()
		sec := provesInHand(t, func() *GoalStackNode {
			return ctx.Theorem(goal, func(a *Argument, both Fact) {
				a.Simplified(closed3())
				p := a.Conjuncts(GroupPremises(closed3(), both.At(a.Term("3"))), "all at 3,1", "all at 3,2")
				a.Show("done", By(p[0], p[1]))
			})
		})
		require.True(t, sec != nil && sec.Proved())
	})
}

// A law's reading at a resident structure fact is such a named fact:
// the reading brought in a second time is the hypothesis the first
// left, the chapters' `a.Simplified(curve.Smooth)` followed by the same
// reading in a premise group.
func TestInstallFactResident_AReadingAlreadyResidentIsBound(t *testing.T) {
	const goal = "readMon(readPlus, readZero) ⇒ readQ(readPlus(readZero, readZero)) ⇒ readQ(readZero)"
	build := func(times int) *GoalStackNode {
		e := makeReadingTestEnv()
		return provesInHand(t, func() *GoalStackNode {
			return e.ctx.Theorem(goal, func(a *Argument, mon, held Fact) {
				reading := Read(depName("zz_read_law"), mon)
				var law Fact
				for range times {
					law = a.Simplified(reading)
				}
				a.Show("done", By(law, held))
			})
		})
	}
	once, thrice := build(1), build(3)
	require.True(t, once != nil && once.Proved() && thrice != nil && thrice.Proved())
	assert.Equal(t, treeSize(once), treeSize(thrice), "a reading brought in again adds no node to the tree")
}
