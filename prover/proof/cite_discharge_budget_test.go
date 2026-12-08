package proof

import (
	"context"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/utils"
)

func TestCiteDischargeUsesContext(t *testing.T) {
	x := ext.Var("x", core.TypeBool())
	p := ext.Var("p", core.TypeBool())
	q := ext.Var("q", core.TypeBool())
	goal := ext.Var("goal", core.TypeBool())
	law := ext.ForAll(x)(x.Imply(q.Core()).Core()).Core()
	root := CreateGoalStack(prop.MakeProp(goal.Core(), p.Core(), law))
	i, err := findHypIndex(root.Goal, law)
	if err != nil {
		t.Fatal(err)
	}
	if !ApplySpecialize(root, []SpecializeHyp{{HypIndex: i, Witnesses: []core.Term{p.Core()}}}, false) {
		t.Fatal("the cited guard did not specialize")
	}

	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	func() {
		defer func() {
			if cut, ok := utils.AsCut(recover()); !ok || cut.Cause != context.Canceled {
				t.Fatalf("discharge did not report the canceled context: %+v", cut)
			}
		}()
		ApplyCiteDischarge(ctx, root.Clone())
	}()

	ApplyCiteDischarge(context.Background(), root)
	leaves := root.UnsolvedLeaves()
	if len(leaves) != 1 || !leaves[0].Goal.HasHyp(q.Core()) {
		t.Fatal("the same cited guard did not discharge on retry")
	}
}
