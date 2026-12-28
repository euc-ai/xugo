// step_time_test.go — the step times a build records for an env that
// collects them (step_time.go): one record per verb call with the verb,
// its source line, the ministeps it ran and the labels enclosing it; a
// By one record of its own whatever it runs inside; a verb's own time
// leaving out the verbs its body ran; nothing recorded under an env
// without a collector.

package proof

import (
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
)

// stepTimedProof runs an induction proof under e's env and returns the
// time the build took.
//
//	R(_0), ∀n. R(n) ⇒ R(suc n) ⊢ R(k)
func stepTimedProof(t *testing.T, e *givenTestEnv) time.Duration {
	n := Var("n", numType)
	stepHyp := ForAll(n)(e.R.Apply(n).Imply(e.R.Apply(sucOf(n))))
	base := e.R.Apply(zeroTerm)

	start := time.Now()
	sec := e.ctx.Section(MakeProp(e.R.Apply(e.k), base, stepHyp))
	sec.Do(Derive(func(a *Argument) {
		law := a.Hyp(stepHyp.Core())
		atZero := a.Hyp(base.Core())
		a.Have("R holds at one", MakeProp(e.R.Apply(sucOf(zeroTerm))), By(atZero, law.At(zeroTerm)))
		a.Induct(e.k)
		a.Base("base k = 0: the base hypothesis IS the goal", Assumption())
		a.Step("step k → suc k: the induction hypothesis feeds the step law", func(a *Argument, ih Fact) {
			law := a.Hyp(stepHyp.Core())
			a.Show("the step law at k carries R(k) to R(suc k)", By(ih, law.At(e.k)))
		})
	}))
	require.True(t, sec.Proved(), "the section did not close")
	return time.Since(start)
}

// TestStepTimes_RecordsEachStep: under a collector every verb and every
// By is one record, named for the author.
func TestStepTimes_RecordsEachStep(t *testing.T) {
	e := makeGivenTestEnv()
	times := &StepTimes{}
	e.ctx.Env.StepTimes = times
	build := stepTimedProof(t, e)

	byVerb := map[string][]StepTime{}
	var inSteps time.Duration
	for _, st := range times.Steps {
		byVerb[st.Verb] = append(byVerb[st.Verb], st)
		inSteps += st.Wall
		require.GreaterOrEqual(t, st.Wall, time.Duration(0), "a step's own time is never negative: %+v", st)
		require.Regexp(t, `prover/proof/step_time_test\.go:\d+$`, st.Site, "every step is written in this file: %+v", st)
	}
	require.LessOrEqual(t, inSteps, build, "the steps' own times sum to no more than the build")

	// The Have: its assert, at its line, outside every label; then its
	// By, a record of its own under the Have's label, ended before the
	// Have ends.
	have := byVerb["Have"]
	require.Len(t, have, 2, "the Have and its By: %+v", times.Steps)
	require.Equal(t, "By", have[0].Kind)
	require.Equal(t, []string{"have: R holds at one"}, have[0].Labels)
	require.Equal(t, "AssertStep", have[1].Kind)
	require.Empty(t, have[1].Labels)
	// No step a By ran inside is a record of its own.
	for _, st := range times.Steps {
		require.NotContains(t, st.Kind, "ByStep", "a By's inner step recorded apart from it: %+v", st)
	}

	// The opener ran as Induct; the Base branch ran its Assumption.
	require.Len(t, byVerb["Induct"], 1)
	require.Equal(t, "InductionStep", byVerb["Induct"][0].Kind)
	require.Len(t, byVerb["Base"], 1)
	require.Equal(t, "Assumption", byVerb["Base"][0].Kind)

	// The Show under the Step branch: its By under the branch's label
	// and the Show's, then the Show itself under the branch's label.
	show := byVerb["Show"]
	require.Len(t, show, 2, "the Show and its By: %+v", times.Steps)
	require.Equal(t, "By", show[0].Kind)
	require.Equal(t, []string{
		"step k → suc k: the induction hypothesis feeds the step law",
		"the step law at k carries R(k) to R(suc k)",
	}, show[0].Labels)
	require.Equal(t, "", show[1].Kind, "the Show ran no ministep of its own")
	require.Equal(t, []string{"step k → suc k: the induction hypothesis feeds the step law"}, show[1].Labels)

	// The Step branch's own time leaves out the Show and its By, which
	// ended before it.
	step := byVerb["Step"]
	require.Len(t, step, 1)
	var showAndBy time.Duration
	for _, st := range show {
		showAndBy += st.Wall
	}
	require.LessOrEqual(t, step[0].Wall+showAndBy, build)
	last := times.Steps[len(times.Steps)-1]
	require.Equal(t, "Step", last.Verb, "the branch verb ends after the verbs its body ran: %+v", last)
	// A verb's line is the author's call.
	for _, st := range times.Steps {
		require.False(t, strings.Contains(st.Site, "derive.go") || strings.Contains(st.Site, "branch.go"), "%+v", st)
	}
}

// TestStepTimes_NoneWithoutCollector: an env without a collector times
// nothing and keeps no labels.
func TestStepTimes_NoneWithoutCollector(t *testing.T) {
	e := makeGivenTestEnv()
	require.Nil(t, e.ctx.Env.StepTimes)
	stepTimedProof(t, e)
	require.Empty(t, e.ctx.timer.frames)
	require.Nil(t, e.ctx.timer.labels)
}

// TestStepTimes_InnerFramesTakenOut: a frame's own time leaves out the
// frames closed inside it, so a block and the steps of its body are not
// counted twice; under a By nothing opens, and the By's time is whole.
func TestStepTimes_InnerFramesTakenOut(t *testing.T) {
	s := &Script{Env: &ProverEnv{StepTimes: &StepTimes{}}}
	s.timer.push(stepFrame{sort: frameVerb, verb: "Have", site: "x.go:1"})
	time.Sleep(2 * time.Millisecond)
	s.timer.push(stepFrame{sort: frameVerb, verb: "Show", site: "x.go:2"})
	time.Sleep(10 * time.Millisecond)
	s.endFrame()
	s.endFrame()
	steps := s.Env.StepTimes.Steps
	require.Len(t, steps, 2)
	require.Equal(t, "Show", steps[0].Verb)
	require.Equal(t, "Have", steps[1].Verb)
	require.GreaterOrEqual(t, steps[0].Wall, 10*time.Millisecond)
	require.Less(t, steps[1].Wall, 10*time.Millisecond, "the outer frame's own time leaves the inner out")

	require.True(t, s.beginBy("ByArith", "x.go:3"))
	require.False(t, s.beginBy("By", "x.go:4"))
	require.False(t, s.beginStep(_Assumption{}))
	time.Sleep(3 * time.Millisecond)
	s.endFrame()
	steps = s.Env.StepTimes.Steps
	require.Len(t, steps, 3)
	require.Equal(t, StepTime{Kind: "ByArith", Site: "x.go:3", Wall: steps[2].Wall}, steps[2])
	require.GreaterOrEqual(t, steps[2].Wall, 3*time.Millisecond)
	require.Empty(t, s.timer.frames)

	// A Script.Do outside every verb is a frame of its own; under a
	// verb it joins the verb's kinds, each once.
	require.True(t, s.beginStep(_Assumption{}))
	s.endFrame()
	require.Equal(t, "Assumption", s.Env.StepTimes.Steps[3].Kind)
	s.timer.push(stepFrame{sort: frameVerb, verb: "Do", site: "x.go:5"})
	require.False(t, s.beginStep(_Assumption{}))
	require.False(t, s.beginStep(_Assumption{}))
	require.False(t, s.beginStep(_StripImp{}))
	s.endFrame()
	require.Equal(t, "Assumption,StripImp", s.Env.StepTimes.Steps[4].Kind)
}
