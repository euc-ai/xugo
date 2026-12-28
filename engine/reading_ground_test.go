package engine

import (
	"context"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/ext"
)

// A `read_at` at a GROUND instance — an entry or a reading taken at a
// `term_specialize` table, a hypothesis at its `terms` — is the Go
// `law.Read(inst.At(w…))`: a `by` reads it as the ground instance and
// the law at its components, and emit renders the reading back.

// interOpenAtDimension is `U ∩ W` open in ℝⁿ from the two sets open:
// topological_space.InterOpen states `∀T:is_topology(A). ∀u v. u ∈ T ∧
// v ∈ T ⇒ u ∩ v ∈ T`, and euclidean_topology.EuclideanTopology `∀n.
// is_topology(euclidean_topology(n))`, an instance entry with a binder of
// its own.
const interOpenAtDimension = "n:num, U:set(num → real), W:set(num → real) ⊢ " +
	"U ∈ euclidean_topology(n) ⇒ W ∈ euclidean_topology(n) ⇒ U ∩ W ∈ euclidean_topology(n)"

// interOpenInFamily is the same under a resident family of topologies,
// `∀j. is_topology(T(j))`.
const interOpenInFamily = "T:(num → set(set(A))), k:num, U:set(A), W:set(A) ⊢ " +
	"(∀j:num. is_topology(T(j))) ⇒ U ∈ T(k) ⇒ W ∈ T(k) ⇒ U ∩ W ∈ T(k)"

func groundReadingBy(hyps []int, l LemmaWithSpec) TacticReq {
	req := TacticReq{Type: "by", WithLemmas: []LemmaWithSpec{l}}
	for _, h := range hyps {
		req.ByHyps = append(req.ByHyps, hyp(h))
	}
	return req
}

func TestEmitSection_ReadingAtAGroundInstanceRendersAsRead(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	e := byArithEngine(t)
	zero := 0
	strips := func(n int) []string { return slicesRepeat("strip_imp", n) }

	t.Run("by, at an entry taken at its parameter", func(t *testing.T) {
		src := emitReading(t, e, "vector/vec_critical_point", interOpenAtDimension, strips(2),
			groundReadingBy([]int{0, 1}, LemmaWithSpec{
				Key:            "topological_space.InterOpen",
				ReadAt:         &ReadAtSpec{Key: "euclidean_topology.EuclideanTopology", TermSpecialize: map[string]string{"n": "n"}},
				TermSpecialize: map[string]string{"u": "U", "v": "W"},
			}))
		flat := strings.Join(strings.Fields(src), " ")
		assert.Contains(t, flat, "By(h, h2, At(topological_space.InterOpen.Read(At(euclidean_topology.EuclideanTopology, n)), U, W))", "--- source: ---\n%s", src)
		assert.Equal(t, 1, strings.Count(src, "EuclideanTopology"),
			"the ground instance is the reading's own: the premise the session added for it is not printed a second time\n--- source: ---\n%s", src)
		assert.NotContains(t, src, "TODO", "--- source: ---\n%s", src)
	})
	t.Run("by, at a hypothesis taken at a term", func(t *testing.T) {
		src := emitReading(t, e, "topology/continuous", interOpenInFamily, strips(3),
			groundReadingBy([]int{1, 2}, LemmaWithSpec{
				Key:            "topological_space.InterOpen",
				ReadAt:         &ReadAtSpec{HypIndex: &zero, Terms: []string{"k"}},
				TermSpecialize: map[string]string{"u": "U", "v": "W"},
			}))
		flat := strings.Join(strings.Fields(src), " ")
		assert.Regexp(t, `topological_space\.InterOpen\.Read\(At\(\w+, k\)\)`, flat, "--- source: ---\n%s", src)
		assert.Equal(t, 1, strings.Count(flat, ", k)"), "the hypothesis at k is printed once, inside the reading\n--- source: ---\n%s", src)
		assert.NotContains(t, src, "TODO", "--- source: ---\n%s", src)
	})
	t.Run("by, at a reading taken at a term", func(t *testing.T) {
		stmt := "R:ring_ops(A), S:set(D) ⊢ comm_ring_on(R) ⇒ abelian_group_on(module_additive_group(free_module_record(R, S)))"
		src := emitReading(t, e, "algebra/ring/polynomial/free_algebra", stmt, strips(1),
			groundReadingBy(nil, LemmaWithSpec{
				Key: "module.AddAbelianGroupOn",
				ReadAt: &ReadAtSpec{Key: "free_module.FreeModuleOn", ReadAt: &ReadAtSpec{HypIndex: &zero},
					TermSpecialize: map[string]string{"S": "S"}},
			}))
		flat := strings.Join(strings.Fields(src), " ")
		assert.Regexp(t, `module\.AddAbelianGroupOn\.Read\(At\(free_module\.FreeModuleOn\.Read\(\w+\), S\)\)`, flat, "--- source: ---\n%s", src)
		assert.Equal(t, 1, strings.Count(src, "FreeModuleOn"), "--- source: ---\n%s", src)
		assert.NotContains(t, src, "TODO", "--- source: ---\n%s", src)
	})
	t.Run("by, through a reading of a hypothesis taken at a term", func(t *testing.T) {
		stmt := "R:(num → ring_ops(A)), k:num, S:set(D) ⊢ (∀j:num. comm_ring_on(R(j))) ⇒ " +
			"abelian_group_on(module_additive_group(free_module_record(R(k), S)))"
		src := emitReading(t, e, "algebra/ring/polynomial/free_algebra", stmt, strips(1),
			groundReadingBy(nil, LemmaWithSpec{
				Key: "module.AddAbelianGroupOn",
				ReadAt: &ReadAtSpec{Key: "free_module.FreeModuleOn", ReadAt: &ReadAtSpec{HypIndex: &zero, Terms: []string{"k"}},
					TermSpecialize: map[string]string{"S": "S"}},
			}))
		flat := strings.Join(strings.Fields(src), " ")
		assert.Regexp(t, `module\.AddAbelianGroupOn\.Read\(At\(free_module\.FreeModuleOn\.Read\(At\(\w+, k\)\), S\)\)`, flat, "--- source: ---\n%s", src)
		assert.Equal(t, 1, strings.Count(src, "FreeModuleOn"), "--- source: ---\n%s", src)
		assert.NotContains(t, src, "TODO", "--- source: ---\n%s", src)
	})
	t.Run("simp_with, at a hypothesis taken at a term", func(t *testing.T) {
		stmt := "R:(num → ring_ops(A)), k:num, x:A, y:A ⊢ (∀j:num. comm_ring(R(j))) ⇒ " +
			"R(k).add(R(k).mul(R(k).zero, x), y) = R(k).add(R(k).zero, y)"
		src := emitReading(t, e, "algebra/field/field", stmt, strips(1), TacticReq{
			Type:       "simp_with",
			WithLemmas: []LemmaWithSpec{{Key: "comm_ring.MulLeftZero", ReadAt: &ReadAtSpec{HypIndex: &zero, Terms: []string{"k"}}}},
		})
		flat := strings.Join(strings.Fields(src), " ")
		assert.Regexp(t, `Simp\(Fwd\(comm_ring\.MulLeftZero\.Read\(At\(\w+, k\)\)\)\)`, flat, "--- source: ---\n%s", src)
	})
}

// slicesRepeat is n copies of s.
func slicesRepeat(s string, n int) []string {
	out := make([]string, n)
	for i := range out {
		out[i] = s
	}
	return out
}

// The premises of a reading at a ground instance are the two it stands
// for, resolved as the lists resolve them written out, and the record
// holds the tuple the instance is taken at.
func TestByTactic_ReadingAtAGroundInstanceIsItsTwoPremises(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	e := byArithEngine(t)
	sid, gid := bareArithLeaf(t, e, interOpenInFamily, "strip_imp", "strip_imp", "strip_imp")
	s, err := e.getSession(sid)
	require.NoError(t, err)
	goal := s.goalIndex[gid].node.Goal
	zero := 0
	reading := LemmaWithSpec{
		Key:            "topological_space.InterOpen",
		ReadAt:         &ReadAtSpec{HypIndex: &zero, Terms: []string{"k"}},
		TermSpecialize: map[string]string{"u": "U", "v": "W"},
	}

	read, err := e.byReadingPremises(s, goal, reading, nil)
	require.NoError(t, err)
	require.Len(t, read.specs, 2, "the ground instance, then the law")
	instance, law := read.specs[0], read.specs[1]
	assert.True(t, instance.Resident)
	assert.True(t, instance.Install.Conclusion().AlphaEquals(goal.Hyp(0)), "the ∀-hypothesis")
	require.Len(t, instance.Witnesses, 1)
	assert.Equal(t, "k", ext.PrintTerm(instance.Witnesses[0]))
	entry, ok := registryEntry("topological_space.InterOpen")
	require.True(t, ok)
	assert.True(t, law.Install.AlphaEquals(entry.Statement().Prop), "the law as stated")
	assert.False(t, law.ReadingUnder)
	printed := make([]string, len(law.Witnesses))
	for i, w := range law.Witnesses {
		printed[i] = ext.PrintTerm(w)
	}
	assert.Equal(t, []string{"T(k)", "U", "W"}, printed, "the instance's component, then the table's witnesses")
	require.NotNil(t, law.Reading)
	assert.True(t, law.Reading.Under.AlphaEquals(goal.Hyp(0)))
	require.Len(t, law.Reading.Ground, 1)
	assert.Equal(t, 1, read.standing, "the law stands for the authored entry")
	require.Len(t, read.sources, 1, "the law's claim certifies against its entry")

	// The whole request: the two-premise spelling resolves to the same
	// premises, and a list that names the ground instance itself holds
	// it once.
	premisesOf := func(req TacticReq) []string {
		premises, _, _, err := e.byPremiseSpecs(s, goal, req)
		require.NoError(t, err)
		out := make([]string, len(premises))
		for i, p := range premises {
			ws := make([]string, len(p.Witnesses))
			for j, w := range p.Witnesses {
				ws[j] = ext.PrintTerm(w)
			}
			out[i] = ext.PrintTerm(p.Install.Conclusion()) + " @ " + strings.Join(ws, ", ")
		}
		return out
	}
	read2 := premisesOf(TacticReq{Type: "by", ByHyps: []ByHypSpec{hyp(1), hyp(2)}, WithLemmas: []LemmaWithSpec{reading}})
	atK := ByHypSpec{HypIndex: &zero, Terms: []string{"k"}}
	two := premisesOf(TacticReq{Type: "by", ByHyps: []ByHypSpec{hyp(1), hyp(2), atK}, WithLemmas: []LemmaWithSpec{{
		Key: "topological_space.InterOpen", TermSpecialize: map[string]string{"T": "T(k)", "u": "U", "v": "W"}}}})
	assert.Equal(t, two, read2, "the reading is the hypothesis at k and the law at T(k), U, W")
	listed := premisesOf(TacticReq{Type: "by", ByHyps: []ByHypSpec{atK, hyp(1), hyp(2)}, WithLemmas: []LemmaWithSpec{reading}})
	assert.Len(t, listed, 4, "the ground instance the list names is not added a second time")

	res := byReading(t, e, sid, gid, reading.Key, reading.ReadAt, reading.TermSpecialize)
	require.False(t, res.Success, "the two open sets are premises of the close")
	res, err = e.ApplyStep(context.Background(), sid, &ApplyStepRequest{GoalID: gid,
		Tactic: TacticReq{Type: "by", ByHyps: []ByHypSpec{hyp(1), hyp(2)}, WithLemmas: []LemmaWithSpec{reading}}})
	require.NoError(t, err)
	require.True(t, res.Success, "diagnostics: %v", res.Diagnostics)
	assert.Equal(t, "close", res.Effect)
}

// The refusals: an instance with binders of its own read bare, naming
// the ground instance; `terms` beside a key and `term_specialize`
// beside a hypothesis, each naming the other; a table that pins a
// binder out of the fact's prefix; and `lemma`, which cites no reading
// at a ground instance.
func TestReadAt_GroundInstanceRefusals(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	e := byArithEngine(t)
	zero := 0
	refused := func(stmt string, strips []string, tactic TacticReq, want ...string) {
		t.Helper()
		sid, gid := bareArithLeaf(t, e, stmt, strips...)
		res, err := e.ApplyStep(context.Background(), sid, &ApplyStepRequest{GoalID: gid, Tactic: tactic})
		require.NoError(t, err)
		require.False(t, res.Success)
		require.NotEmpty(t, res.Diagnostics)
		for _, fragment := range want {
			assert.Contains(t, res.Diagnostics[0].Message, fragment)
		}
	}
	two := []string{"strip_imp", "strip_imp"}
	table := map[string]string{"u": "U", "v": "W"}
	interOpen := func(at *ReadAtSpec) TacticReq {
		return groundReadingBy([]int{0, 1}, LemmaWithSpec{Key: "topological_space.InterOpen", ReadAt: at, TermSpecialize: table})
	}
	refused(interOpenAtDimension, two, interOpen(&ReadAtSpec{Key: "euclidean_topology.EuclideanTopology"}),
		"the instance states ∀n.is_topology(euclidean_topology(n))",
		"the instance states the structure under its own binders (n): read the law at the fact taken at witnesses",
		"term_specialize inside read_at")
	refused(interOpenAtDimension, two, interOpen(&ReadAtSpec{Key: "euclidean_topology.EuclideanTopology", Terms: []string{"n"}}),
		"read_at: terms grounds a hypothesis — an entry or a reading is taken at witnesses by term_specialize")
	refused(interOpenAtDimension, two,
		interOpen(&ReadAtSpec{Key: "euclidean_topology.EuclideanTopology", TermSpecialize: map[string]string{"m": "n"}}),
		"read_at: euclidean_topology.EuclideanTopology")
	three := []string{"strip_imp", "strip_imp", "strip_imp"}
	refused(interOpenInFamily, three,
		groundReadingBy([]int{1, 2}, LemmaWithSpec{Key: "topological_space.InterOpen", TermSpecialize: table,
			ReadAt: &ReadAtSpec{HypIndex: &zero, TermSpecialize: map[string]string{"j": "k"}}}),
		"read_at: term_specialize names the binders of an entry or a reading — a hypothesis is taken at witnesses by terms")
	refused(interOpenInFamily, three, TacticReq{Type: "lemma", LemmaKey: "topological_space.InterOpen",
		ReadAt: &ReadAtSpec{HypIndex: &zero, Terms: []string{"k"}}},
		"lemma: read_at at a ground instance", "a `by` takes the reading as a premise", "read_at:{\"hyp_index\": i}")
}

// groundReadingLeaf opens, in family, the statement down to its leaf:
// the binders introduced, every antecedent a hypothesis.
func groundReadingLeaf(t *testing.T, family, statement string) (*Engine, *Session) {
	t.Helper()
	e, s := boundSession(t, family)
	addTextGoal(t, s, statement)
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "intro"})
	for {
		_, _, more := ext.MatchesIMPLY(soleGoal(t, e, s.ID).Statement.Conclusion())
		if !more {
			return e, s
		}
		applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	}
}

// hypsWhere are the indices of the goal's hypotheses that are, or are
// not, ∀-headed.
func hypsWhere(g GoalView, forAll bool) []int {
	var out []int
	for i := range g.Statement.NumHyps() {
		if ext.MatchesFORALL(g.Statement.Hyp(i)).IsZero() != forAll {
			out = append(out, i)
		}
	}
	return out
}

// TestEmitSection_ReadingAtAGroundInstanceReplays: the member emit
// renders from a `by` whose premise is a law read at a ground instance
// — `Law.Read(At(inst, w…))` — lands and passes its source check, the
// Go macro reading the premise back as the premises the session
// recorded.
func TestEmitSection_ReadingAtAGroundInstanceReplays(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	t.Run("an entry taken at its parameter", func(t *testing.T) {
		e, s := groundReadingLeaf(t, "vector/vec_critical_point", "∀n:num. ∀U W:set(num → real). "+
			"U ∈ euclidean_topology(n) ⇒ W ∈ euclidean_topology(n) ⇒ U ∩ W ∈ euclidean_topology(n)")
		res := applyOnSoleGoal(t, e, s.ID, groundReadingBy([]int{0, 1}, LemmaWithSpec{
			Key:            "topological_space.InterOpen",
			ReadAt:         &ReadAtSpec{Key: "euclidean_topology.EuclideanTopology", TermSpecialize: map[string]string{"n": "n₀"}},
			TermSpecialize: map[string]string{"u": "U₀", "v": "W₀"},
		}))
		require.Equal(t, "close", res.Effect)
		out, err := e.EmitSection(&EmitSectionRequest{SessionID: s.ID, Section: 0, FuncName: "Build_ZzReadAtGroundEntry"})
		require.NoError(t, err)
		flat := strings.Join(strings.Fields(out.Go), " ")
		assert.Contains(t, flat, "topological_space.InterOpen.Read(At(euclidean_topology.EuclideanTopology, n))", "--- source: ---\n%s", out.Go)
		replayEmittedInFamily(t, "vector/vec_critical_point", "ZzReadAtGroundEntry", out)
	})
	t.Run("a hypothesis taken at a term", func(t *testing.T) {
		e, s := groundReadingLeaf(t, "vector/vec_critical_point", "∀T:(num → set(set(A))). ∀k:num. ∀U W:set(A). "+
			"(∀j:num. is_topology(T(j))) ⇒ U ∈ T(k) ⇒ W ∈ T(k) ⇒ U ∩ W ∈ T(k)")
		goal := soleGoal(t, e, s.ID)
		family := hypsWhere(goal, true)
		require.Len(t, family, 1)
		res := applyOnSoleGoal(t, e, s.ID, groundReadingBy(hypsWhere(goal, false), LemmaWithSpec{
			Key:            "topological_space.InterOpen",
			ReadAt:         &ReadAtSpec{HypIndex: &family[0], Terms: []string{"k₀"}},
			TermSpecialize: map[string]string{"u": "U₀", "v": "W₀"},
		}))
		require.Equal(t, "close", res.Effect)
		out, err := e.EmitSection(&EmitSectionRequest{SessionID: s.ID, Section: 0, FuncName: "Build_ZzReadAtGroundHyp"})
		require.NoError(t, err)
		flat := strings.Join(strings.Fields(out.Go), " ")
		assert.Regexp(t, `topological_space\.InterOpen\.Read\(At\(\w+, k\)\)`, flat, "--- source: ---\n%s", out.Go)
		replayEmittedInFamily(t, "vector/vec_critical_point", "ZzReadAtGroundHyp", out)
	})
	t.Run("a reading taken at a term, and through a hypothesis taken at one", func(t *testing.T) {
		e, s := groundReadingLeaf(t, "algebra/ring/polynomial/free_algebra", "∀R:(num → ring_ops(A)). ∀k:num. ∀S:set(D). "+
			"(∀j:num. comm_ring_on(R(j))) ⇒ abelian_group_on(module_additive_group(free_module_record(R(k), S)))")
		family := hypsWhere(soleGoal(t, e, s.ID), true)
		require.Len(t, family, 1)
		res := applyOnSoleGoal(t, e, s.ID, groundReadingBy(nil, LemmaWithSpec{
			Key: "module.AddAbelianGroupOn",
			ReadAt: &ReadAtSpec{Key: "free_module.FreeModuleOn", ReadAt: &ReadAtSpec{HypIndex: &family[0], Terms: []string{"k₀"}},
				TermSpecialize: map[string]string{"S": "S₀"}},
		}))
		require.Equal(t, "close", res.Effect)
		out, err := e.EmitSection(&EmitSectionRequest{SessionID: s.ID, Section: 0, FuncName: "Build_ZzReadThroughGroundHyp"})
		require.NoError(t, err)
		flat := strings.Join(strings.Fields(out.Go), " ")
		assert.Regexp(t, `module\.AddAbelianGroupOn\.Read\(At\(free_module\.FreeModuleOn\.Read\(At\(\w+, k\)\), S\)\)`, flat, "--- source: ---\n%s", out.Go)
		assert.Equal(t, 1, strings.Count(out.Go, "FreeModuleOn"), "--- source: ---\n%s", out.Go)
		replayEmittedInFamily(t, "algebra/ring/polynomial/free_algebra", "ZzReadThroughGroundHyp", out)
	})
	t.Run("a reading with a loose letter taken at a term", func(t *testing.T) {
		e, s := groundReadingLeaf(t, "algebra/ring/polynomial/free_algebra", "∀R:ring_ops(A). ∀S:set(D). "+
			"comm_ring_on(R) ⇒ abelian_group_on(module_additive_group(free_module_record(R, S)))")
		zero := 0
		res := applyOnSoleGoal(t, e, s.ID, groundReadingBy(nil, LemmaWithSpec{
			Key: "module.AddAbelianGroupOn",
			ReadAt: &ReadAtSpec{Key: "free_module.FreeModuleOn", ReadAt: &ReadAtSpec{HypIndex: &zero},
				TermSpecialize: map[string]string{"S": "S₀"}},
		}))
		require.Equal(t, "close", res.Effect)
		out, err := e.EmitSection(&EmitSectionRequest{SessionID: s.ID, Section: 0, FuncName: "Build_ZzReadAtGroundReading"})
		require.NoError(t, err)
		flat := strings.Join(strings.Fields(out.Go), " ")
		assert.Regexp(t, `module\.AddAbelianGroupOn\.Read\(At\(free_module\.FreeModuleOn\.Read\(\w+\), S\)\)`, flat, "--- source: ---\n%s", out.Go)
		assert.Equal(t, 1, strings.Count(out.Go, "FreeModuleOn"), "--- source: ---\n%s", out.Go)
		replayEmittedInFamily(t, "algebra/ring/polynomial/free_algebra", "ZzReadAtGroundReading", out)
	})
}
