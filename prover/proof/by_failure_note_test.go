package proof

import (
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
)

// A By whose premise obligation finds no certificate names, in its
// failure note, each premise cited at a type instance. The premise list
// the note walks is the executor's: a reading under a resident
// hypothesis has its hypothesis inserted as a premise of its own
// (withHypothesisPremises) and the readings move to the front
// (withReadingsFirst), so the list is longer than the author's and in
// another order. The note names each premise by its own description.
func TestBy_InstanceNoteNamesThePremiseAfterAReadingsHypothesis(t *testing.T) {
	e := makeReadingTestEnv()
	monAtInd := e.ctx.Const("readMon", MakeFun(MakeFun(TypeInd, MakeFun(TypeInd, TypeInd)), MakeFun(TypeInd, TypeBool)))
	resident := monAtInd.Apply(e.plus, e.zero).Core()
	leaf := core.MakeProp(e.Q.Apply(e.zero).Core(), resident)

	described := []string{"the law read under the instance", "zz_read_law at (readPlus, readZero)"}
	premises := []byPremise{
		{install: e.law, readingUnder: true, describe: described[0]},
		{install: e.law, witnesses: []Term{e.plus.Core(), e.zero.Core()}, describe: described[1]},
	}
	hypotheses := [][]Term{{resident}, nil}
	premises = withReadingsFirst(withHypothesisPremises(leaf, premises, hypotheses, described))
	require.Len(t, premises, 3, "the reading's hypothesis joins the list as a premise of its own")

	note := witnessedInstanceNote(premises)
	require.Contains(t, note, "premise zz_read_law at (readPlus, readZero) is cited at the instance")
	require.NotContains(t, note, "premise the law read under the instance is cited")
}
