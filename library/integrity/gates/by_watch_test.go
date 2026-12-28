package gates

import (
	"bytes"
	"strings"
	"sync"
	"testing"
	"time"
)

// lockedBuffer is a buffer the watch's timers and the test both use.
type lockedBuffer struct {
	mu  sync.Mutex
	buf bytes.Buffer
}

func (b *lockedBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.Write(p)
}

func (b *lockedBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.String()
}

// TestByWatch_NamesAByThatDoesNotEnd: a By still running at the line is
// printed with its label and left running; one still running at the
// deadline is printed again, with every goroutine, and the process is
// ended with status 2. A By that has ended is named at neither.
func TestByWatch_NamesAByThatDoesNotEnd(t *testing.T) {
	const label = "By(the round; the kit) at round.go:12"
	watch := func(out *lockedBuffer, exited chan int) byWatch {
		return byWatch{member: "family.Member", pass: "the run for its rows",
			line: 20 * time.Millisecond, deadline: 200 * time.Millisecond,
			out: out, exit: func(code int) { exited <- code }}
	}

	t.Run("still running at the deadline", func(t *testing.T) {
		out, exited := &lockedBuffer{}, make(chan int, 1)
		ended := watch(out, exited).started(label)
		defer ended()
		select {
		case code := <-exited:
			if code != 2 {
				t.Errorf("the process is ended with status %d, want 2", code)
			}
		case <-time.After(30 * time.Second):
			t.Fatalf("the watch did not end the process at its deadline; it printed:\n%s", out)
		}
		printed := out.String()
		atLine, atDeadline, _ := strings.Cut(printed, "a By exceeded 200ms")
		for name, part := range map[string]string{"at the line": atLine, "at the deadline": atDeadline} {
			if !strings.Contains(part, label) {
				t.Errorf("%s the By is not named; printed:\n%s", name, printed)
			}
		}
		if !strings.Contains(atLine, "family.Member, the run for its rows: a By has run for 20ms and has not ended") {
			t.Errorf("the line's report does not name the member, the pass and the time; printed:\n%s", printed)
		}
		if !strings.Contains(atDeadline, "goroutine") {
			t.Errorf("the deadline's report holds no goroutine; printed:\n%s", printed)
		}
	})

	t.Run("ended between the line and the deadline", func(t *testing.T) {
		out, exited := &lockedBuffer{}, make(chan int, 1)
		ended := watch(out, exited).started(label)
		deadline := time.Now().Add(30 * time.Second)
		for !strings.Contains(out.String(), "has not ended") {
			if time.Now().After(deadline) {
				t.Fatal("the watch did not name the By at its line")
			}
			time.Sleep(time.Millisecond)
		}
		ended()
		select {
		case <-exited:
			// The By may have ended after the deadline's timer fired on a
			// slow machine: the report then says so.
			if !strings.Contains(out.String(), "a By exceeded") {
				t.Error("the process was ended with no report")
			}
		case <-time.After(600 * time.Millisecond):
			if strings.Contains(out.String(), "a By exceeded") {
				t.Errorf("a By that ended is reported at the deadline:\n%s", out)
			}
		}
	})

	t.Run("ended before the line", func(t *testing.T) {
		out, exited := &lockedBuffer{}, make(chan int, 1)
		w := watch(out, exited)
		w.line, w.deadline = time.Hour, 2*time.Hour
		w.started(label)()
		if printed := out.String(); printed != "" {
			t.Errorf("a By that ended at once is reported:\n%s", printed)
		}
	})
}
