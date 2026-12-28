package clause

import (
	"runtime"
	"strconv"
	"sync/atomic"
	"testing"
	"time"

	"github.com/euc-ai/xugo/ext"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// disjunctionOfPairs is (a₀ ∧ b₀) ∨ (a₁ ∧ b₁) ∨ … over n pairs of
// distinct atoms: a term of 2n atoms whose conjunctive normal form has 2ⁿ
// clauses.
func disjunctionOfPairs(n int) *ext.TermWrapper {
	var s *ext.TermWrapper
	for i := n - 1; i >= 0; i-- {
		k := TermName(strconv.Itoa(i))
		pair := Var("a_"+k, TypeBool).And(Var("b_"+k, TypeBool))
		if s == nil {
			s = pair
		} else {
			s = pair.Or(s)
		}
	}
	return s
}

// goroutinesDuring runs f and returns the largest number of goroutines
// seen while it ran, over the number before it.
func goroutinesDuring(f func()) int {
	before := runtime.NumGoroutine()
	var peak atomic.Int64
	stop, stopped := make(chan struct{}), make(chan struct{})
	go func() {
		defer close(stopped)
		for {
			select {
			case <-stop:
				return
			default:
			}
			if n := int64(runtime.NumGoroutine()); n > peak.Load() {
				peak.Store(n)
			}
			runtime.Gosched()
		}
	}()
	f()
	close(stop)
	<-stopped
	return int(peak.Load()) - before
}

// TestCNFRewrite_ADistributionRunsNoWiderThanTheProcessors: the
// conversion of a term whose normal form is exponential in its size is
// cut off, by the size of a conjunction or by its context, and what the
// cut-off leaves to finish is the rewrites then in flight. A conversion
// holds them to the processors: the conjuncts and the disjunct sides it
// has no free slot for are rewritten on the goroutine that reached them.
// With a goroutine for every subterm reached, this term has hundreds of
// thousands in flight before its first conjunction is too large, and a
// term with large atoms, tens of thousands within the cut-off's half
// second, each with a simplification to finish.
func TestCNFRewrite_ADistributionRunsNoWiderThanTheProcessors(t *testing.T) {
	s := disjunctionOfPairs(24)
	var err error
	start := time.Now()
	over := goroutinesDuring(func() {
		_, err = cnfRewriteWithTimeout(t.Context(), s)
	})
	require.Error(t, err, "2²⁴ clauses are no normal form the conversion returns")
	// The sampler is one goroutine, the conversion's own are its slots.
	assert.LessOrEqual(t, over, runtime.GOMAXPROCS(0),
		"a conversion runs on its caller's goroutine and at most one more for each other processor")
	t.Logf("%d goroutines over the caller's, cut off after %s", over, time.Since(start))
}

// TestCNFRewrite_ADistributionAssemblesByPosition: a conversion returns
// the normal form it returns on one processor, where every subterm is
// rewritten on the caller's goroutine in order.
func TestCNFRewrite_ADistributionAssemblesByPosition(t *testing.T) {
	// (a₀ ∧ b₀) ∨ … over 5 pairs: 32 clauses, under the size threshold.
	s := disjunctionOfPairs(5)
	wide, err := cnfRewrite(t.Context(), s)
	require.NoError(t, err)
	require.NotNil(t, wide)

	narrow, err := (&distribution{slots: make(chan struct{})}).rewrite(t.Context(), s)
	require.NoError(t, err)
	require.NotNil(t, narrow)
	assertTermAlphaEqual(t, Rhs(wide), Rhs(narrow))
	assert.Equal(t, 32, decomposeANDlen(Rhs(wide)))
}
