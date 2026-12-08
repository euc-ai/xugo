package engine

import (
	"context"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// TestSetDriver_UnionOfFamiliesReadsAsItsMember: a class X — a set —
// lies in the union of the families T(r) over the positive r exactly
// when it lies in one of them. The two sides are one membership, and the
// set driver reads them to one formula: the leaf closes with no
// refutation, so the recorder writes no key for it. Read apart — the
// equation `X = f(z)` of image's rule kept under the union, pointwise in
// the image stated outright — the leaf went to the refuter as an
// equivalence of two formulas (geometric_curve's GeometricPicZeroUnion,
// at the classes of degree zero of the levels).
func TestSetDriver_UnionOfFamiliesReadsAsItsMember(t *testing.T) {
	families := []struct{ name, binders, family string }{
		{"image", "∀f:(B → set(A)). ∀S:(num → set(B)).", "image(f, S(r))"},
		{"insert", "∀a:(num → set(A)). ∀F:(num → set(set(A))).", "insert(a(r), F(r))"},
		{"set_builder", "∀f:(B → set(A)). ∀S:(num → set(B)).", "{f(z) | z:B | z ∈ S(r)}"},
	}
	for _, fam := range families {
		t.Run(fam.name, func(t *testing.T) {
			goal := fam.binders + " ∀X:set(A). " +
				"X ∈ ⋃{" + fam.family + " | r:num | 0 < r} ⇔ ∃r:num. 0 < r ∧ X ∈ " + fam.family
			e := newEngine(statedSessionEnv())
			ctx := context.Background()
			info, err := e.CreateSession(ctx)
			require.NoError(t, err)
			s, err := e.getSession(info.ID)
			require.NoError(t, err)
			addTextGoal(t, s, goal)
			applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
			state, err := e.InspectState(ctx, s.ID)
			require.NoError(t, err)
			require.Len(t, state.Goals, 1)

			res, err := e.ApplyStep(ctx, s.ID, &ApplyStepRequest{GoalID: state.Goals[0].ID, Tactic: TacticReq{Type: "by", Settac: true}})
			require.NoError(t, err)
			require.True(t, res.Success, "the set driver left the leaf open; diagnostics: %v", res.Diagnostics)
			require.True(t, s.sections[0].root.Proved())
			var records string
			for _, d := range res.Diagnostics {
				if d.Type == DiagByRecords {
					records = d.Message
				}
			}
			assert.Contains(t, records, "Records nothing", "the two sides are one formula, closed with no refutation")
		})
	}
}
