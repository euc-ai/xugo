package gates

import (
	"crypto/sha256"
	"fmt"
	"slices"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/library/internal/replayplan"
)

// The reference always replays the entire requested scope. Run the
// intersection with the advice in a separate process, so warming and
// preceding siblings can differ. Never credit either run for the other.
func (q *replayQueue) differential(t *testing.T, worker string, links *replayLinks, job familyJob, ref *replayTask) {
	ref.cmd.Env = append(ref.cmd.Env, "XUGO_SOURCE_EVIDENCE=1")
	for _, e := range job.batch {
		if _, ok := links.inventory.Plan.Selected[e.Name]; ok {
			ref.selected = append(ref.selected, e)
		}
	}
	if len(ref.selected) == 0 {
		return
	}
	inc := prepareReplayChild(t, worker, job.fam, ref.selected, links)
	inc.cmd.Env = append(inc.cmd.Env, "XUGO_SOURCE_EVIDENCE=1")
	ref.incremental = inc
	q.tasks = append(q.tasks, inc)
}

func (task *replayTask) compare(t *testing.T, job familyJob, plan *replayplan.Plan) {
	t.Helper()
	var subset map[string]replayRecord
	if inc := task.incremental; inc != nil {
		<-inc.done
		subset = readReplayResults(t, inc.path, task.selected)
		if inc.err != nil {
			t.Errorf("incremental child: %v\n%s", inc.err, inc.output.Bytes())
		}
	}
	t.Logf("differential: %d selected, %d reference entries", len(task.selected), len(job.batch))
	for _, e := range job.batch {
		if e.ServedAsAxiom() {
			continue
		}
		_, selected := plan.Selected[e.Name]
		if err := compareReplay(e.Name, selected, task.records[e.Name], subset[e.Name]); err != nil {
			t.Error(err)
		}
	}
}

func compareReplay(name string, selected bool, ref, inc replayRecord) error {
	if !selected {
		if ref.State != "ok" {
			return fmt.Errorf("plan missed %s: reference state %q", name, ref.State)
		}
		if inc.State != "" {
			return fmt.Errorf("unselected incremental result for %s", name)
		}
		return nil
	}
	if ref.State != "ok" || inc.State != "ok" || ref.Key != inc.Key || ref.Evidence == "" || ref.Evidence != inc.Evidence {
		return fmt.Errorf("%s: reference %s (%s), incremental %s (%s)", name, ref.State, ref.Evidence, inc.State, inc.Evidence)
	}
	return nil
}

// This fingerprint is a diagnostic after both kernel and record checks.
// Assumptions have process-local IDs, so sort each certificate's set.
func replayEvidence(certs []core.ThmCert, reads, opens, used []string) string {
	h := sha256.New()
	fmt.Fprintf(h, "%q %q %q\n", reads, opens, used)
	for _, c := range certs {
		var assumptions []string
		for _, a := range c.Assumes() {
			assumptions = append(assumptions, fmt.Sprintf("%d/%s", a.Door, a.Statement.AlphaKey()))
		}
		slices.Sort(assumptions)
		fmt.Fprintf(h, "%q %q\n", c.AlphaKey(), assumptions)
	}
	return fmt.Sprintf("%x", h.Sum(nil))
}
