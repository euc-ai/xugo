package proof

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"google.golang.org/protobuf/proto"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/prover/tactic"
)

// TestStructuralTactic_ProtoRoundTrip is the regression test for the
// "_TacticStep does not support proto serialization" panic: each
// structural sub-tactic must emit a proto without panicking, and the
// proto must survive a Marshal/Unmarshal round-trip on its own oneof arm.
func TestStructuralTactic_ProtoRoundTrip(t *testing.T) {
	cases := []struct {
		name string
		step _Step
		arm  func(*StepProto) bool
	}{
		{"Rewrite", _Rewrite{}, func(p *StepProto) bool { return p.GetRewrite() != nil }},
		{"SplitConj", _SplitConj{}, func(p *StepProto) bool { return p.GetSplitConj() != nil }},
		{"SplitDisj", _SplitDisj{}, func(p *StepProto) bool { return p.GetSplitDisj() != nil }},
		{"StripImp", _StripImp{}, func(p *StepProto) bool { return p.GetStripImp() != nil }},
		{"StripQuant", _StripQuant{}, func(p *StepProto) bool { return p.GetStripQuant() != nil }},
		{"StripQuant1", _StripQuant1{}, func(p *StepProto) bool { return p.GetStripQuant1() != nil }},
		{"OpenTelescope", _OpenTelescope{items: []tactic.TelescopeItem{{Binder: 0}, {Binder: -1, Pieces: []tactic.PieceRef{{Block: 0, Index: 1}}}}}, func(p *StepProto) bool {
			o := p.GetOpenTelescope()
			return o != nil && len(o.GetItems()) == 2 && o.GetItems()[1].GetBinder() == -1 && o.GetItems()[1].GetPieces()[0].GetIndex() == 1
		}},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			pb := ext.NewPoolBuilder()
			var p isStepProto_Step
			require.NotPanics(t, func() { p = tc.step.proto(pb) })
			require.NotNil(t, p)

			bytes, err := proto.Marshal(&StepProto{Step: p})
			require.NoError(t, err)
			var decoded StepProto
			require.NoError(t, proto.Unmarshal(bytes, &decoded))
			assert.True(t, tc.arm(&decoded), "round-trip should preserve the step's oneof arm")
		})
	}
}

// TestHypIndexPayload_RoundTrip pins the wire contract for the optional
// hyp_index of _SplitDisj / _SplitHypIff / _SplitHypImply: a
// Marshal/Unmarshal round-trip preserves an explicit index and
// preserves "unset" (nil) — emit renders the two differently.
func TestHypIndexPayload_RoundTrip(t *testing.T) {
	idx := 15
	for _, tc := range []struct {
		name     string
		explicit _Step
		unset    _Step
		get      func(*StepProto) *HypIndexProto
	}{
		{"SplitDisj", _SplitDisj{hypIndex: &idx}, _SplitDisj{}, (*StepProto).GetSplitDisj},
		{"SplitHypIff", _SplitHypIff{hypIndex: &idx}, _SplitHypIff{}, (*StepProto).GetSplitHypIff},
		{"SplitHypImply", _SplitHypImply{hypIndex: &idx}, _SplitHypImply{}, (*StepProto).GetSplitHypImply},
	} {
		roundTrip := func(t *testing.T, step _Step) *HypIndexProto {
			pb := ext.NewPoolBuilder()
			raw, err := proto.Marshal(&StepProto{Step: step.proto(pb)})
			require.NoError(t, err)
			var decoded StepProto
			require.NoError(t, proto.Unmarshal(raw, &decoded))
			payload := tc.get(&decoded)
			require.NotNil(t, payload)
			return payload
		}
		t.Run(tc.name+"/explicit", func(t *testing.T) {
			payload := roundTrip(t, tc.explicit)
			require.NotNil(t, payload.HypIndex, "explicit hyp_index must survive round-trip")
			assert.Equal(t, int32(15), *payload.HypIndex)
		})
		t.Run(tc.name+"/unset", func(t *testing.T) {
			assert.Nil(t, roundTrip(t, tc.unset).HypIndex, "unset hyp_index must stay unset")
		})
	}
}

// TestStripQuantPayload_RoundTrip pins the wire contract of strip_quant:
// the hyp index and the count each survive a Marshal/Unmarshal
// round-trip, set or unset, and a step that opens the whole prefix
// carries no count. The payload reads the records written before it had
// a count: HypIndexProto's bytes decode to the same index and no count,
// and the empty payload to neither.
func TestStripQuantPayload_RoundTrip(t *testing.T) {
	idx := 15
	roundTrip := func(t *testing.T, step _Step) *StripQuantProto {
		pb := ext.NewPoolBuilder()
		raw, err := proto.Marshal(&StepProto{Step: step.proto(pb)})
		require.NoError(t, err)
		var decoded StepProto
		require.NoError(t, proto.Unmarshal(raw, &decoded))
		payload := decoded.GetStripQuant()
		require.NotNil(t, payload)
		return payload
	}
	t.Run("pick-first", func(t *testing.T) {
		payload := roundTrip(t, _StripQuant{})
		assert.Nil(t, payload.HypIndex)
		assert.Nil(t, payload.Count)
	})
	t.Run("at a hypothesis, the whole prefix", func(t *testing.T) {
		payload := roundTrip(t, StripQuantAt(idx).(_StripQuant))
		require.NotNil(t, payload.HypIndex)
		assert.Equal(t, int32(15), *payload.HypIndex)
		assert.Nil(t, payload.Count, "a strip of the whole prefix is written without a count")
	})
	t.Run("at a hypothesis, its first binders", func(t *testing.T) {
		payload := roundTrip(t, StripQuantAtFirst(idx, 5).(_StripQuant))
		require.NotNil(t, payload.HypIndex)
		assert.Equal(t, int32(15), *payload.HypIndex)
		require.NotNil(t, payload.Count)
		assert.Equal(t, int32(5), *payload.Count)
	})
	t.Run("a record written before the count", func(t *testing.T) {
		at := int32(idx)
		raw, err := proto.Marshal(&HypIndexProto{HypIndex: &at})
		require.NoError(t, err)
		var decoded StripQuantProto
		require.NoError(t, proto.Unmarshal(raw, &decoded))
		require.NotNil(t, decoded.HypIndex)
		assert.Equal(t, int32(15), *decoded.HypIndex)
		assert.Nil(t, decoded.Count)

		var empty StripQuantProto
		require.NoError(t, proto.Unmarshal(nil, &empty))
		assert.Nil(t, empty.HypIndex)
		assert.Nil(t, empty.Count)
	})
	t.Run("a count names its hypothesis", func(t *testing.T) {
		requirePanicContains(t, "names no hypothesis", func() { _StripQuant{count: 2}.apply(MakeProp(T)) })
		requirePanicContains(t, "count must be ≥ 1", func() { StripQuantAtFirst(idx, 0) })
	})
}
