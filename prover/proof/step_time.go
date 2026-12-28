// step_time.go — the wall time each step of a build holds, for the
// author who asks which step of a slow member to reshape.
//
// A harness that wants the times hands the env a StepTimes
// (ProverEnv.StepTimes) and reads it once the build has ended; an env
// without one records nothing, and the build runs the same steps either
// way. The unit timed is the step as the author wrote it:
//
//   - an Argument verb (Have, Simplified, Do, When, …) from its call to
//     its return, the verbs the blocks in its body run taken out of its
//     time — a Have is charged its claim and its assert, not the body
//     that proves the claim. A verb a verb runs for the same statement
//     (the Do of a Simplified) continues the statement's frame;
//   - a By, from its first premise read to the end of its ladder,
//     whatever it runs inside, taken out of the verb that ran it;
//   - a Script.Do outside every verb (a Chain-form Case body, a script
//     with no Argument), its Case bodies' steps taken out.
//
// Each record names its step by the verb, the source line the verb is
// written at, the kinds of the ministeps the verb ran through Script.Do,
// and the labels of the Have, Case and Show blocks enclosing it,
// outermost first.

package proof

import (
	"fmt"
	"runtime"
	"slices"
	"strings"
	"time"
)

// StepTime is the wall time one step of a build held, with what an
// author needs to find the step: its kind, the verb and source position
// it was written at and the labels of the blocks enclosing it.
type StepTime struct {
	// Kind is the step's kind: a By's constructor (By, ByArith, BySets,
	// ByChase, ByIndex, …); for a verb, the type names of the ministeps
	// it ran through Script.Do (AssertStep, StripImp, …), joined by
	// commas, empty for a verb that ran its steps another way; for a
	// Script.Do outside the verbs, its ministep's type name.
	Kind string
	// Verb is the Argument verb the step is, or ran under (Do, Have,
	// Show, Simplified, When, …); empty for a step run outside the verbs.
	Verb string
	// Site is the source position the step is written at, as
	// `library/proofs/….go:line`: a By's own call, else the verb's.
	// Empty where none was captured.
	Site string
	// Labels are the labels of the Have, Case and Show blocks the step
	// runs inside, outermost first.
	Labels []string
	// Wall is the step's own wall time.
	Wall time.Duration
}

// StepTimes collects the StepTime of every step a build runs, in the
// order the steps ended.
type StepTimes struct {
	Steps []StepTime
}

// stepLabel is one block of the chain of labels enclosing the steps
// now running: the chain is shared by every step under a block, so a
// step records a pointer and the path is spelled only when read.
type stepLabel struct {
	label  string
	parent *stepLabel
}

// path is the chain's labels, outermost first.
func (l *stepLabel) path() []string {
	n := 0
	for c := l; c != nil; c = c.parent {
		n++
	}
	if n == 0 {
		return nil
	}
	out := make([]string, n)
	for c := l; c != nil; c = c.parent {
		n--
		out[n] = c.label
	}
	return out
}

// frameSort is what a timed frame stands for.
type frameSort uint8

const (
	// frameVerb is an Argument verb's call.
	frameVerb frameSort = iota
	// frameBy is a By's run: no frame opens under it.
	frameBy
	// frameStep is a Script.Do outside every verb.
	frameStep
)

// stepFrame is one step being timed.
type stepFrame struct {
	sort  frameSort
	start time.Time
	// inner is the time of the frames closed inside this one, taken
	// out of its own time when it closes.
	inner time.Duration
	// verb and site name the step: the verb and its call for a verb
	// frame, the enclosing verb and the By's call for a By.
	verb, site string
	// labels is the chain enclosing the step when it began.
	labels *stepLabel
	// kinds lists the ministeps a verb ran through Script.Do, each once.
	kinds []string
}

// stepTimer is the Script's timing state: the frames of the steps
// running and the labels enclosing them.
type stepTimer struct {
	frames []stepFrame
	labels *stepLabel
}

// collecting reports whether the env collects step times.
func (s *Script) collecting() bool {
	return s.Env != nil && s.Env.StepTimes != nil
}

// innermost is the frame of the step running, nil outside every step.
func (st *stepTimer) innermost() *stepFrame {
	if n := len(st.frames); n > 0 {
		return &st.frames[n-1]
	}
	return nil
}

// push opens a frame.
func (st *stepTimer) push(f stepFrame) {
	f.start = time.Now()
	f.labels = st.labels
	st.frames = append(st.frames, f)
}

// beginVerb opens the frame of the Argument verb the author's code is
// calling, read off the stack (verbAt), and returns what closes it at
// the verb's return. A verb called by a verb for the same statement —
// the same source position — continues the statement's frame, and
// returns a closer that does nothing. Nothing opens when no env
// collects.
func (s *Script) beginVerb() func() {
	if !s.collecting() {
		return func() {}
	}
	verb, site := verbAt()
	st := &s.timer
	if in := st.innermost(); in != nil && in.sort == frameVerb && in.site == site && site != "" {
		return func() {}
	}
	st.push(stepFrame{sort: frameVerb, verb: verb, site: site})
	return s.endFrame
}

// beginBy opens a By's frame and reports whether it did: not under
// another By, whose steps are its own, and not when no env collects.
// A frame opened is closed by endFrame, deferred by the caller. The By
// is named by its kind, the verb that runs it and its own call.
func (s *Script) beginBy(kind, site string) bool {
	if !s.collecting() {
		return false
	}
	st := &s.timer
	verb := ""
	for i := len(st.frames) - 1; i >= 0 && verb == ""; i-- {
		switch st.frames[i].sort {
		case frameBy:
			return false
		case frameVerb:
			verb = st.frames[i].verb
		}
	}
	st.push(stepFrame{sort: frameBy, verb: verb, site: site, kinds: []string{kind}})
	return true
}

// beginStep notes a Script.Do: under a verb its kind joins the verb's
// record and no frame opens; under a By nothing is noted; outside both a
// frame of its own opens, and beginStep reports so. A frame opened is
// closed by endFrame, deferred by the caller.
func (s *Script) beginStep(step _Step) bool {
	if !s.collecting() {
		return false
	}
	st := &s.timer
	kind := stepKind(step)
	if in := st.innermost(); in != nil {
		switch in.sort {
		case frameBy:
			return false
		case frameVerb:
			if !slices.Contains(in.kinds, kind) {
				in.kinds = append(in.kinds, kind)
			}
			return false
		}
	}
	st.push(stepFrame{sort: frameStep, kinds: []string{kind}})
	return true
}

// endFrame closes the innermost frame and records its step: the step's
// own time is the frame's less the frames closed inside it, and the
// frame's whole time joins the enclosing frame's inner time.
func (s *Script) endFrame() {
	st := &s.timer
	n := len(st.frames)
	f := st.frames[n-1]
	st.frames = st.frames[:n-1]
	elapsed := time.Since(f.start)
	if n > 1 {
		st.frames[n-2].inner += elapsed
	}
	s.Env.StepTimes.Steps = append(s.Env.StepTimes.Steps, StepTime{
		Kind:   strings.Join(f.kinds, ","),
		Verb:   f.verb,
		Site:   f.site,
		Labels: f.labels.path(),
		Wall:   elapsed - f.inner,
	})
}

// pushLabel enters a labeled block — a Case body, a branch, a Show —
// and returns what leaves it. Nothing is kept when no env collects.
func (s *Script) pushLabel(label string) func() {
	if !s.collecting() {
		return func() {}
	}
	st := &s.timer
	prev := st.labels
	st.labels = &stepLabel{label: label, parent: prev}
	return func() { st.labels = prev }
}

// verbAt reads off the stack the Argument verb the author's code is
// calling and the source position of the call: the innermost frame
// outside this package is the call, and the frame of this package just
// inside it is the verb (Simplified for the Do it runs, Obtain for the
// guard obtainN calls). A test file of this package stands for the
// author's. The walk is bounded: a call that reaches no frame outside
// the package within it has no verb and no site.
func verbAt() (verb, site string) {
	var pcs [8]uintptr
	n := runtime.Callers(3, pcs[:])
	frames := runtime.CallersFrames(pcs[:n])
	for {
		fr, more := frames.Next()
		if !strings.HasPrefix(fr.File, packageSourceDir) || strings.HasSuffix(fr.File, "_test.go") {
			if fr.File == "" {
				return "", ""
			}
			return verb, fmt.Sprintf("%s:%d", strings.TrimPrefix(fr.File, moduleSourceRoot), fr.Line)
		}
		// The function's bare name: a generic verb's instantiation
		// (`FixAs[...]`) is cut.
		name := fr.Function
		if i := strings.IndexByte(name, '['); i >= 0 {
			name = name[:i]
		}
		if i := strings.LastIndexByte(name, '.'); i >= 0 {
			verb = name[i+1:]
		}
		if !more {
			return "", ""
		}
	}
}

// packageSourceDir is the directory this package's files are compiled
// under, the path a frame of its own carries.
var packageSourceDir = moduleSourceRoot + "prover/proof/"

// stepKind names a ministep for a StepTime: its type name without the
// package and the leading underscore.
func stepKind(step _Step) string {
	name := fmt.Sprintf("%T", step)
	if i := strings.LastIndexByte(name, '.'); i >= 0 {
		name = name[i+1:]
	}
	return strings.TrimPrefix(name, "_")
}
