package visualize

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/library/proofdag"
	"github.com/euc-ai/xugo/library/proofdata"
)

// A unit with a narrative has a page of its own that is the narrative's:
// it draws the narrative's river and no proof graph, every link to the
// unit leads there, a page's script knows it, and the site holds the
// narrative with its formulas set — a code span aside — beside its
// proof's data, and a page for each tongue it gives its questions in.
// The narratives the site's directory holds are held to the corpus by
// Integrity (gates.TestLintSiteNarratives); this one is written here.
func TestNarrativePages(t *testing.T) {
	c, _ := load(t)
	const id = "algebra/field/number_field/dedekind_critical_line.RiemannHypothesis"
	written := &Narrative{
		Watershed: NarrativeWatershed{
			Title: "The zeros of $\\zeta$", Root: "R", Nodes: map[string]string{"R": id},
			Streams: []NarrativeStream{{Title: "the root", Description: "It reads $s = 1/2$.", Edges: [][2]string{}}},
		},
		QA: []NarrativeAnswer{{
			Question: "Where is $s$?",
			Answer:   "On $s = 1/2$, written `$x$` in a code span.",
			Zh:       &NarrativeSaid{Question: "$s$ 在哪里？", Answer: "在 $s = 1/2$ 上。"},
		}},
	}
	dir := t.TempDir()
	at := strings.TrimSuffix(strings.TrimPrefix(narrativeFile(id), siteNarrativeDir), narrativeEnding)
	require.NoError(t, WriteNarrative(filepath.Join(dir, filepath.FromSlash(at)+narrativeEnding), written))

	s := NewSite(c, "xugo browse --write")
	require.NoError(t, s.Narratives(dir))
	require.Len(t, s.told, 1)
	told := s.told[id]
	require.NotNil(t, told)
	paths := s.Paths()
	require.True(t, s.hasOwn(id))
	require.Contains(t, paths, MemberPage(id))
	require.Contains(t, paths, narrativeFile(id))
	require.Contains(t, paths, narrativeDataFile(id))
	require.Equal(t, pathEscape(pageAddress(MemberPage(id))), s.link(id))

	page, err := s.File(MemberPage(id))
	require.NoError(t, err)
	require.Contains(t, string(page), `id="river"`)
	require.NotContains(t, string(page), `id="svg-proof"`)
	require.Contains(t, string(page), `data-member="`+id+`"`)
	require.NotContains(t, string(page), pageSideSlot)

	var held Narrative
	siteFile(t, s, narrativeFile(id), &held)
	require.Equal(t, *told.narrative, held)
	require.Equal(t, s.Told()[id], held)
	require.Equal(t, id, held.Watershed.Nodes[held.Watershed.Root])
	require.Contains(t, held.Watershed.Title, "<math>")
	for _, stream := range held.Watershed.Streams {
		require.NotContains(t, stream.Title+stream.Description, "$")
		require.Contains(t, stream.Description, "<math>")
	}
	for _, qa := range held.QA {
		require.NotContains(t, texCodeSpan.ReplaceAllString(qa.Question+qa.Answer, ""), "$")
		require.Contains(t, qa.Answer, "`$x$`", "a code span is left as written")
		require.NotContains(t, qa.Zh.Question+qa.Zh.Answer, "$")
	}
	require.Equal(t, []string{"zh"}, told.tongues)

	at, part, ok := narrativeAt(narrativeFile(id))
	require.True(t, ok)
	require.Empty(t, part)
	require.Equal(t, id, at)
	at, part, ok = narrativeAt(narrativeDataFile(id))
	require.True(t, ok)
	require.Equal(t, narrativeDataPart, part)
	require.Equal(t, id, at)
	for _, tongue := range told.tongues {
		require.Contains(t, paths, TonguePage(id, tongue))
		for i, qa := range held.QA {
			require.NotNil(t, qa.in(tongue), "question %d in %s", i+1, tongue)
		}
		in, err := s.File(TonguePage(id, tongue))
		require.NoError(t, err)
		require.Contains(t, string(in), `data-tongue="`+tongue+`"`)
	}
	require.Contains(t, string(s.page(proofGraphTemplate)), `"`+id+`"`, "a page's script knows the unit has a page of its own")
}

// A narrative that a page could not show is refused, with what is wrong
// with it.
func TestNarrateRefuses(t *testing.T) {
	c, _ := load(t)
	const id = "algebra/field/number_field/dedekind_critical_line.RiemannHypothesis"
	const other = "algebra/field/number_field/dedekind_critical_line.ZetaZeroReflection"
	good := func() *Narrative {
		return &Narrative{
			Watershed: NarrativeWatershed{
				Title: "t", Root: "R", Nodes: map[string]string{"R": id, "D": other},
				Streams: []NarrativeStream{{Title: "s", Description: "what $x^2$ gives [the root](xugo:" + id + ")", Edges: [][2]string{{"D", "R"}}}},
			},
			QA: []NarrativeAnswer{{Question: "q", Answer: "a `$not a formula$`"}},
		}
	}
	site := func() *Site { return NewSite(c, "xugo browse") }

	s := site()
	require.NoError(t, s.Narrate(id, good()))
	require.Contains(t, s.told[id].narrative.Watershed.Streams[0].Description, mathOpen)
	require.Equal(t, "a `$not a formula$`", s.told[id].narrative.QA[0].Answer)
	require.ErrorContains(t, s.Narrate(id, good()), "two narratives")
	_, err := s.File(narrativeDataFile(other))
	require.ErrorIs(t, err, ErrNoPage)
	page, err := s.File(MemberPage(other))
	require.NoError(t, err)
	require.Contains(t, string(page), `id="svg-proof"`)

	for _, refused := range []struct {
		wrong func(n *Narrative)
		says  string
	}{
		{func(n *Narrative) { n.Watershed.Root = "D" }, "the watershed's root"},
		{func(n *Narrative) { n.Watershed.Nodes["D"] = "algebra/no_such_family.Nothing" }, `node "D"`},
		{func(n *Narrative) { n.Watershed.Streams[0].Edges[0][0] = "X" }, "no node"},
		{func(n *Narrative) { n.Watershed.Streams[0].Edges[0] = [2]string{"R", "D"} }, "the edge R → D is no longer the corpus's: the proof of " + other + " does not stand on " + id},
		{func(n *Narrative) { n.Watershed.Streams[0].Edges[0] = [2]string{"D", "D"} }, "the edge D → D is no longer the corpus's"},
		{func(n *Narrative) { n.QA[0].Answer = "[gone](xugo:algebra/no_such_family.Nothing)" }, "question 1"},
		{func(n *Narrative) { n.QA[0].Question = `$\nosuchcommand$` }, "question 1"},
		{func(n *Narrative) { n.Watershed.Streams[0].Description = `$\nosuchcommand$` }, "stream 0"},
	} {
		n := good()
		refused.wrong(n)
		require.ErrorContains(t, site().Narrate(id, n), refused.says)
	}
	require.Error(t, site().Narrate("algebra/no_such_family.Nothing", good()))
}

// A directory of narratives is read by its files' paths: a file names
// its unit, and a file that is no narrative, or is another unit's, is
// refused by name. A narrative is written as its file and read back the
// same.
func TestNarrativesDirectory(t *testing.T) {
	c, _ := load(t)
	const id = "algebra/field/number_field/dedekind_critical_line.RiemannHypothesis"
	n := &Narrative{
		Watershed: NarrativeWatershed{Title: "t <a> & b", Root: "R", Nodes: map[string]string{"R": id}, Streams: []NarrativeStream{{Title: "s", Edges: [][2]string{}}}},
		QA:        []NarrativeAnswer{},
	}
	at := strings.TrimSuffix(strings.TrimPrefix(narrativeFile(id), siteNarrativeDir), narrativeEnding)

	dir := t.TempDir()
	file := filepath.Join(dir, filepath.FromSlash(at)+narrativeEnding)
	require.NoError(t, WriteNarrative(file, n))
	text, err := os.ReadFile(file)
	require.NoError(t, err)
	require.Contains(t, string(text), `"t <a> & b"`)
	back, err := ReadNarrative(file)
	require.NoError(t, err)
	require.Equal(t, n, back)

	s := NewSite(c, "xugo browse")
	require.NoError(t, s.Narratives(dir))
	require.Len(t, s.told, 1)
	require.Contains(t, s.Paths(), narrativeDataFile(id))
	require.NoError(t, NewSite(c, "xugo browse").Narratives(filepath.Join(dir, "none")))

	elsewhere := filepath.Join(t.TempDir(), "algebra", "field", "number_field", "dedekind_critical_line", "DedekindCriticalLine"+narrativeEnding)
	require.NoError(t, WriteNarrative(elsewhere, n))
	require.ErrorContains(t, NewSite(c, "xugo browse").Narratives(filepath.Dir(filepath.Dir(filepath.Dir(filepath.Dir(filepath.Dir(elsewhere)))))), "the watershed's root")

	stray := t.TempDir()
	require.NoError(t, WriteNarrative(filepath.Join(stray, filepath.FromSlash(at)+"."+narrativeDataPart+narrativeEnding), n))
	require.ErrorContains(t, NewSite(c, "xugo browse").Narratives(stray), "a narrative is at")

	// A narrative's questions in another tongue are in its own file.
	require.NoError(t, WriteNarrative(filepath.Join(stray, filepath.FromSlash(at)+".zh"+narrativeEnding), n))
	require.ErrorContains(t, NewSite(c, "xugo browse").Narratives(stray), "a narrative is at")

	misspelt := filepath.Join(t.TempDir(), filepath.FromSlash(at)+narrativeEnding)
	require.NoError(t, os.MkdirAll(filepath.Dir(misspelt), 0o755))
	require.NoError(t, os.WriteFile(misspelt, []byte(`{"watershed":{"titel":"t"}}`), 0o644))
	_, err = ReadNarrative(misspelt)
	require.ErrorContains(t, err, "titel")
}

// The site holds a narrated proof's data beside its narrative, computed
// from the corpus and computed once.
func TestNarrativeProofData(t *testing.T) {
	c, _ := load(t)
	const id = "analysis/lp_quotient.LpBanach"
	s := NewSite(c, "xugo browse")
	require.NoError(t, s.Narrate(id, &Narrative{Watershed: NarrativeWatershed{Title: "t", Root: "R", Nodes: map[string]string{"R": id}}}))
	var data proofdata.Data
	siteFile(t, s, narrativeDataFile(id), &data)
	require.Equal(t, proofdag.Schema, data.Schema)
	require.Equal(t, id, data.Root)
	require.Len(t, data.Members, len(data.Nodes)+countOutside(data.Members))
	require.NotEmpty(t, data.Members[id].Statement)
	first, err := s.File(narrativeDataFile(id))
	require.NoError(t, err)
	second, err := s.File(narrativeDataFile(id))
	require.NoError(t, err)
	require.Same(t, &first[0], &second[0])
}

func countOutside(members map[string]proofdata.Member) int {
	n := 0
	for _, m := range members {
		if !m.InProofDAG {
			n++
		}
	}
	return n
}

// A narrative redrawn from an outline takes the outline's members and
// edges and keeps its own words: its title, its questions, and for each
// stream that still ends at the same member, the stream's title and
// description.
func TestRedrawn(t *testing.T) {
	written := &Narrative{
		Watershed: NarrativeWatershed{
			Title: "the title", Root: "R", Nodes: map[string]string{"R": "f.R", "A": "f.A", "B": "f.B", "C": "f.C"},
			Streams: []NarrativeStream{
				{Title: "the root's", Description: "what the root's stream gives", Edges: [][2]string{{"A", "R"}}},
				{Title: "B's", Description: "what B's stream gives", Edges: [][2]string{{"C", "B"}, {"B", "R"}, {"C", "A"}}},
			},
		},
		QA: []NarrativeAnswer{{Question: "q", Answer: "a"}},
	}
	outline := &proofdag.Outline{
		Root: "R", Nodes: map[string]string{"R": "f.R", "B": "f.B", "D": "f.D", "E": "f.E"},
		Streams: []proofdag.OutlineStream{
			{End: "R", Edges: [][2]string{}},
			{End: "B", Edges: [][2]string{{"D", "B"}, {"B", "R"}}},
			{End: "E", Edges: [][2]string{{"E", "R"}}},
		},
	}
	with := proofdag.OutlineOptions{Steps: 3, Landmarks: 1, Streams: 3, Add: []string{"f.D"}}
	drawn := Redrawn(written, outline, with)
	require.Equal(t, &with, drawn.Watershed.Outline)
	require.Equal(t, "the title", drawn.Watershed.Title)
	require.Equal(t, written.QA, drawn.QA)
	require.Equal(t, outline.Nodes, drawn.Watershed.Nodes)
	require.Equal(t, []NarrativeStream{
		{Title: "the root's", Description: "what the root's stream gives", Edges: [][2]string{}},
		{Title: "B's", Description: "what B's stream gives", Edges: [][2]string{{"D", "B"}, {"B", "R"}}},
		{Title: "E", Edges: [][2]string{{"E", "R"}}},
	}, drawn.Watershed.Streams)

	fresh := Redrawn(nil, outline, with)
	require.Equal(t, "R", fresh.Watershed.Title)
	require.Empty(t, fresh.QA)
	require.Equal(t, []string{"R", "B", "E"}, []string{fresh.Watershed.Streams[0].Title, fresh.Watershed.Streams[1].Title, fresh.Watershed.Streams[2].Title})
}

// A narrative may give each question and its answer again in Chinese.
// The unit then has a second page, the narrative with those questions
// under its own title and watershed, and the two pages link each other.
// A narrative that gives some questions in Chinese and not the others
// is refused.
func TestNarrativeTongue(t *testing.T) {
	c, _ := load(t)
	const id = "algebra/field/number_field/dedekind_critical_line.RiemannHypothesis"
	const other = "algebra/field/number_field/dedekind_critical_line.ZetaZeroReflection"
	zh := func(question string) *NarrativeSaid {
		return &NarrativeSaid{Question: question, Answer: "见 [这一步](xugo:" + other + ")，其中 $x^2$。"}
	}
	written := func(said ...*NarrativeSaid) *Narrative {
		n := &Narrative{Watershed: NarrativeWatershed{Title: "The theorem", Root: "R", Nodes: map[string]string{"R": id, "D": other},
			Streams: []NarrativeStream{{Title: "a stream", Edges: [][2]string{{"D", "R"}}}}}}
		for i, in := range said {
			n.QA = append(n.QA, NarrativeAnswer{Question: fmt.Sprintf("question %d", i+1), Answer: "an answer", Zh: in})
		}
		return n
	}
	refused := func(n *Narrative, why string) {
		t.Helper()
		require.ErrorContains(t, NewSite(c, "xugo browse --write").Narrate(id, n), why)
	}
	refused(written(zh("问"), nil), "question 2: a narrative gives every question in zh or none")
	refused(written(nil, zh("问")), "question 2: a narrative gives every question in zh or none")
	refused(written(&NarrativeSaid{Question: "问", Answer: "[一步](xugo:no/such.Member)"}), "question 1 in zh")
	refused(written(&NarrativeSaid{Question: `$\nosuchcommand$`, Answer: "答"}), "question 1 in zh")

	plain := NewSite(c, "xugo browse --write")
	require.NoError(t, plain.Narrate(id, written(nil, nil)))
	require.NotContains(t, plain.Paths(), TonguePage(id, "zh"))
	english, err := plain.File(MemberPage(id))
	require.NoError(t, err)
	require.Contains(t, string(english), `data-tongue=""`)
	require.Contains(t, string(english), `<div class="tongues"></div>`)
	_, err = plain.File(TonguePage(id, "zh"))
	require.ErrorIs(t, err, ErrNoPage)

	s := NewSite(c, "xugo browse --write")
	require.NoError(t, s.Narrate(id, written(zh("问"), zh("又问"))))
	require.Contains(t, s.Paths(), TonguePage(id, "zh"))
	var held Narrative
	siteFile(t, s, narrativeFile(id), &held)
	require.Equal(t, "question 1", held.QA[0].Question)
	require.Equal(t, "又问", held.QA[1].Zh.Question)
	require.Contains(t, held.QA[0].Zh.Answer, "<math", "an answer in Chinese is typeset")

	english, err = s.File(MemberPage(id))
	require.NoError(t, err)
	require.Contains(t, string(english), `<a class="pill-btn" lang="zh" href="zh/member/algebra/field/number_field/dedekind_critical_line/RiemannHypothesis">中文</a>`)
	chinese, err := s.File(TonguePage(id, "zh"))
	require.NoError(t, err)
	require.Contains(t, string(chinese), `data-tongue="zh"`)
	require.Contains(t, string(chinese), `<a class="pill-btn" lang="en" href="member/algebra/field/number_field/dedekind_critical_line/RiemannHypothesis">EN</a>`)
	require.Contains(t, string(chinese), `<base href="`+strings.Repeat("../", strings.Count(TonguePage(id, "zh"), "/"))+`" />`)
	require.NotContains(t, string(chinese), narrativeTonguesSlot)
	require.NotContains(t, string(chinese), narrativeTongueSlot)
	title := func(page []byte) string {
		from := strings.Index(string(page), "<title>")
		return string(page)[from : from+strings.Index(string(page)[from:], "</title>")]
	}
	require.Equal(t, title(english), title(chinese), "the two pages have one title")

	_, err = s.File(TonguePage(other, "zh"))
	require.ErrorIs(t, err, ErrNoPage)
	_, err = s.File("xx/" + MemberPage(id))
	require.ErrorIs(t, err, ErrNoPage)
}
