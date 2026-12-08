package emit

import (
	"testing"

	"github.com/euc-ai/xugo/prover/proof"
	"google.golang.org/protobuf/types/known/emptypb"
)

// TestEmit_DischargeStepsRenderAsTheirVerbs: the steps a guard discharge
// records beside its modus ponens — the split of a resident conjunction
// and the three readings of the leaf — each render as the verb that
// runs the step. A discharge a grounding verb stands for prints none of
// them (planCiteDischarge); one the plan does not fold prints them as
// recorded.
func TestEmit_DischargeStepsRenderAsTheirVerbs(t *testing.T) {
	for want, step := range map[string]*proof.StepProto{
		"SplitHypConj()":   {Step: &proof.StepProto_SplitHypConj{SplitHypConj: &emptypb.Empty{}}},
		"MembershipRead()": {Step: &proof.StepProto_MembershipRead{MembershipRead: &emptypb.Empty{}}},
		"RecordRead()":     {Step: &proof.StepProto_RecordRead{RecordRead: &emptypb.Empty{}}},
		"NumeralRead()":    {Step: &proof.StepProto_NumeralRead{NumeralRead: &emptypb.Empty{}}},
	} {
		if got := (&_Emitter{}).emitMiniStep(step); got != want {
			t.Errorf("%T rendered as %q, want %s", step.Step, got, want)
		}
	}
}
