package proof

import (
	"testing"

	"github.com/stretchr/testify/require"
)

func TestLawArguments(t *testing.T) {
	// The second group shares the ring at slot 1 but appears after the
	// ungrouped slot 2. Slot 3 is a reading with an implicit companion.
	pos := 3
	args, err := LawArguments([]LawGroupSpec{
		{Kind: "structure", PremiseIndices: []int{3, 1}},
		{Kind: "module_sum", PremiseIndices: []int{1, 4}, Position: &pos},
		{Kind: "index", Position: &pos},
	}, 6)
	require.NoError(t, err)
	require.Equal(t, []*ByArgumentProto{
		{Inputs: []uint32{0}},
		{Constructor: "StructureLaws", Inputs: []uint32{3, 1}},
		{Inputs: []uint32{2}},
		{Constructor: "ModuleSumLaws", Inputs: []uint32{1, 4}},
		{Constructor: "IndexLaws"},
		{Inputs: []uint32{5}},
	}, args)
	got := OrderLawInputs(args, []ByPremiseSpec{
		{Slot: 1}, {Slot: 2}, {Slot: 3}, {Slot: 4}, {}, {Slot: 5}, {Slot: 6},
	})
	var order []int
	for _, p := range got {
		order = append(order, p.Slot)
	}
	require.Equal(t, []int{1, 4, 0, 2, 3, 5, 6}, order)
	for _, pos := range []int{-1, 7} {
		_, err := LawArguments([]LawGroupSpec{{Kind: "index", Position: &pos}}, 6)
		require.ErrorContains(t, err, "position")
	}
}
