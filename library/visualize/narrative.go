package visualize

// A narrative is a theorem's proof told to a reader, written beside the
// corpus and not computed from it: the proof's outline as a watershed,
// and the questions a reader would ask, each with its answer. A unit
// that has one is given a page of its own (ownpage.go) that shows the
// narrative where every other unit's page draws its graph
// (narrative.html.tmpl); the sidebar is the same.
//
// The site holds a narrative at data/narrative/<family>/<Name>.json, as
// it is written but for its formulas, typeset (tex.go). Beside it is its
// proof's data (proofdata), computed from the corpus the site is read
// from, at data/narrative/<family>/<Name>.proof_data.json: the file the
// page sends a reader's own tools to, for the questions the narrative
// does not ask.
//
// A narrative is written in English, and may give each question and its
// answer again in Chinese, beside the English ones; its title and its
// watershed are written once. One that does has a second page,
// zh/member/<family>/<Name>.html, the same page with the questions in
// Chinese, and the two pages link each other.

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"

	"github.com/euc-ai/xugo/library/proofdag"
	"github.com/euc-ai/xugo/library/proofdata"
)

// NarrativeDir is the directory of the narratives under the site's
// directory, the one that holds landmarks.json: the narrative of the
// unit <family>.<Name> is <family>/<Name>.json there (Site.Narratives).
const NarrativeDir = "narrative"

// siteNarrativeDir is the directory of the narratives in the site.
const siteNarrativeDir = "data/narrative/"

// proofDataPreviews is how many leaders a proof's data lists by each
// measure (proofdag.Analyze).
const proofDataPreviews = 20

// The ending of a narrative's file, and the part the file of its proof's
// data is named by before that ending.
const (
	narrativeEnding   = ".json"
	narrativeDataPart = "proof_data"
)

// narrativeTongues are the tongues a narrative may give its questions
// in beside English, each by the tag its field and its page carry, with
// the name a page links that page by.
var narrativeTongues = map[string]string{"zh": "中文"}

// narrativeEnglish is the name a page in another tongue links the
// English one by.
const narrativeEnglish = "EN"

// Narrative is a narrative as its file writes it.
type Narrative struct {
	Watershed NarrativeWatershed `json:"watershed"`
	QA        []NarrativeAnswer  `json:"qa"`
}

// NarrativeWatershed is the proof's outline: the members it names, each
// under a key, and the citations among them, sorted into streams. Root
// is the key of the theorem the narrative is of. An edge runs from a
// premise to a member that cites it, and is listed in the stream of the
// member it starts from, that member's own flow first; the root's stream
// is the first, whether or not it lists an edge. Outline is how the
// outline was drawn from the proof's DAG, kept so that it is drawn the
// same way again; a page does not read it.
type NarrativeWatershed struct {
	Title     string                   `json:"title"`
	Root      string                   `json:"root"`
	Direction string                   `json:"direction,omitempty"`
	Outline   *proofdag.OutlineOptions `json:"outline,omitempty"`
	Nodes     map[string]string        `json:"nodes"`
	Streams   []NarrativeStream        `json:"streams"`
}

// NarrativeStream is a stream of the watershed: its title, a few words;
// its description, a paragraph on what the stream establishes and what
// that gives the whole proof; and its edges.
type NarrativeStream struct {
	Title       string      `json:"title"`
	Description string      `json:"description,omitempty"`
	Edges       [][2]string `json:"edges"`
}

// NarrativeAnswer is a question and its answer, in prose: paragraphs
// apart by a blank line, `$…$` for a formula, backticks for code, and a
// link written [words](xugo:<family>.<Name>) for words that name a
// member. Zh is the same question and answer in Chinese; a narrative
// gives it to every question or to none.
type NarrativeAnswer struct {
	Question string         `json:"question"`
	Answer   string         `json:"answer"`
	Zh       *NarrativeSaid `json:"zh,omitempty"`
}

// NarrativeSaid is a question and its answer said again in another
// tongue, in the same prose.
type NarrativeSaid struct {
	Question string `json:"question"`
	Answer   string `json:"answer"`
}

// in is the question and its answer in a tongue of narrativeTongues,
// nil where the narrative does not give them.
func (a NarrativeAnswer) in(tongue string) *NarrativeSaid {
	if tongue != "zh" {
		panic(fmt.Sprintf("visualize: %q is no tongue a narrative gives its questions in", tongue))
	}
	return a.Zh
}

// _Told is a narrative as the site holds it, its formulas typeset, with
// the tongues it gives its questions in beside English and its proof's
// data, computed the first time it is asked for and kept encoded.
type _Told struct {
	narrative *Narrative
	tongues   []string

	computed sync.Once
	data     []byte
	dataErr  error
}

// narrativeFile is the path in the site of the narrative of the unit
// with this id, or of a file beside it, that of its proof's data
// (narrativeDataPart).
func narrativeFile(id string, part ...string) string {
	path := siteNarrativeDir + strings.TrimSuffix(strings.TrimPrefix(MemberPage(id), siteMemberDir), ".html")
	for _, p := range part {
		path += "." + p
	}
	return path + narrativeEnding
}

func narrativeDataFile(id string) string {
	return narrativeFile(id, narrativeDataPart)
}

// TonguePage is the path in the site of the page of a unit's narrative
// with its questions in a tongue: the unit's own page's, under the
// tongue.
func TonguePage(id, tongue string) string {
	return tongue + "/" + MemberPage(id)
}

// tongueAt is the id and the tongue of the page of a narrative in
// another tongue that a path names, and false for a path that names
// none.
func tongueAt(path string) (id, tongue string, ok bool) {
	tongue, rest, cut := strings.Cut(path, "/")
	if !cut || narrativeTongues[tongue] == "" {
		return "", "", false
	}
	id, ok = memberAt(rest)
	return id, tongue, ok
}

// narrativeAt is the id of the unit a path of the site holds the
// narrative of, and the part of the file beside the narrative that the
// path names, empty for the narrative itself; false for a path that is
// no such file.
func narrativeAt(path string) (id, part string, ok bool) {
	if !strings.HasPrefix(path, siteNarrativeDir) || !strings.HasSuffix(path, narrativeEnding) {
		return "", "", false
	}
	rest := strings.TrimSuffix(strings.TrimPrefix(path, siteNarrativeDir), narrativeEnding)
	slash := strings.LastIndex(rest, "/")
	if dot := strings.LastIndex(rest, "."); dot > slash {
		rest, part = rest[:dot], rest[dot+1:]
	}
	if slash <= 0 || slash == len(rest)-1 {
		return "", "", false
	}
	return rest[:slash] + "." + rest[slash+1:], part, true
}

// Narratives reads the narratives under a directory and gives each
// unit that has one its narrative's page (Narrate): the narrative of
// <family>.<Name> is the file <family>/<Name>.json. The directory is the
// list of the units whose pages are narratives; one that is not there
// lists none. The files are input: one that does not read as a
// narrative, or is not its unit's, is an error naming the file.
func (s *Site) Narratives(dir string) error {
	if _, err := os.Stat(dir); os.IsNotExist(err) {
		return nil
	}
	return filepath.WalkDir(dir, func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() || !strings.HasSuffix(path, narrativeEnding) {
			return nil
		}
		rel, err := filepath.Rel(dir, path)
		if err != nil {
			return err
		}
		id, part, ok := narrativeAt(siteNarrativeDir + filepath.ToSlash(rel))
		if !ok || part != "" {
			return fmt.Errorf("%s: a narrative is at <family>/<Name>.json", path)
		}
		n, err := ReadNarrative(path)
		if err == nil {
			err = s.Narrate(id, n)
		}
		if err != nil {
			return fmt.Errorf("%s: %v", path, err)
		}
		return nil
	})
}

// ReadNarrative reads a narrative's file. The file is input: one that
// holds a field a narrative has not is an error.
func ReadNarrative(path string) (*Narrative, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var n Narrative
	reader := json.NewDecoder(bytes.NewReader(data))
	reader.DisallowUnknownFields()
	if err := reader.Decode(&n); err != nil {
		return nil, err
	}
	return &n, nil
}

// WriteNarrative writes a narrative as its file: indented, its words as
// they are written, a line a value.
func WriteNarrative(path string, n *Narrative) error {
	var text bytes.Buffer
	writer := json.NewEncoder(&text)
	writer.SetEscapeHTML(false)
	writer.SetIndent("", " ")
	if err := writer.Encode(n); err != nil {
		panic(fmt.Sprintf("visualize: %v", err))
	}
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return err
	}
	return os.WriteFile(path, text.Bytes(), 0o644)
}

// Redrawn is a narrative with its watershed drawn again from an outline
// of the proof (proofdag.Report.Outline). The outline gives the members
// and the edges; the texts are the narrative's. A stream keeps the title
// and the description of the narrative's stream that ends at the same
// member; a stream the narrative has none for is titled by the key of
// the member it ends at and has no description, until the narrative's
// author writes them. The narrative's title and its questions are kept.
// With no narrative, nil, the title is the root's key and there are no
// questions. The options the outline was drawn with are recorded.
func Redrawn(n *Narrative, o *proofdag.Outline, with proofdag.OutlineOptions) *Narrative {
	drawn := &Narrative{
		Watershed: NarrativeWatershed{Title: o.Root, Root: o.Root, Direction: "premise_to_conclusion", Outline: &with, Nodes: o.Nodes},
		QA:        []NarrativeAnswer{},
	}
	kept := map[string]NarrativeStream{}
	if n != nil {
		drawn.Watershed.Title = n.Watershed.Title
		if n.QA != nil {
			drawn.QA = n.QA
		}
		// A member lies in the first stream that lists an edge from it,
		// and its own flow is that edge; the root lies in the first
		// stream. A stream ends at a member of it whose own flow leaves
		// it, and at the root.
		w := n.Watershed
		home, flow := map[string]int{}, map[string]string{}
		for i, stream := range w.Streams {
			for _, edge := range stream.Edges {
				if _, held := home[edge[0]]; !held {
					home[edge[0]], flow[edge[0]] = i, edge[1]
				}
			}
		}
		if _, held := home[w.Root]; !held {
			home[w.Root] = 0
		}
		for _, key := range slices.Sorted(maps.Keys(home)) {
			to, flows := flow[key]
			if at, held := home[to]; !flows || !held || at != home[key] {
				if _, twice := kept[w.Nodes[key]]; !twice && home[key] < len(w.Streams) {
					kept[w.Nodes[key]] = w.Streams[home[key]]
				}
			}
		}
	}
	for _, stream := range o.Streams {
		was := kept[o.Nodes[stream.End]]
		title := was.Title
		if title == "" {
			title = stream.End
		}
		drawn.Watershed.Streams = append(drawn.Watershed.Streams, NarrativeStream{Title: title, Description: was.Description, Edges: stream.Edges})
	}
	return drawn
}

// narrativeTag is a link of a narrative's prose that names a member.
var narrativeTag = regexp.MustCompile(`\]\(xugo:([^)\s]+)\)`)

// Narrate gives a unit its narrative, and with it a page of its own
// that shows the narrative, and a second one for a tongue the narrative
// gives its questions in. The narrative is input, and is refused where a
// page could not show it, or would show what the corpus does not hold:
// its root is not the unit; a node, or a member a link of its prose
// names, is no unit of the corpus; an edge has an end that is no node,
// or runs to a member whose proof does not stand on the member it runs
// from; a formula is one the typesetter does not read; or it gives some
// of its questions in a tongue and not the others.
func (s *Site) Narrate(id string, n *Narrative) error {
	told, err := s.set(id, n)
	if err != nil {
		return err
	}
	if s.told == nil {
		s.told = map[string]*_Told{}
	}
	if s.told[id] != nil {
		return fmt.Errorf("%s has two narratives", id)
	}
	held := &_Told{narrative: told}
	for _, tongue := range slices.Sorted(maps.Keys(narrativeTongues)) {
		if len(told.QA) > 0 && told.QA[0].in(tongue) != nil {
			held.tongues = append(held.tongues, tongue)
		}
	}
	s.told[id] = held
	return nil
}

// text typesets a text of a narrative, its links to members checked:
// each names a unit of the corpus.
func (s *Site) text(text, where string) (string, error) {
	for _, tag := range narrativeTag.FindAllStringSubmatch(text, -1) {
		if err := s.unit(tag[1], where); err != nil {
			return "", err
		}
	}
	typed, err := typeset(text)
	if err != nil {
		return "", fmt.Errorf("%s: %v", where, err)
	}
	return typed, nil
}

// unit checks that an ID a narrative names is a unit of the corpus.
func (s *Site) unit(named, where string) error {
	u, err := s.fold.resolve(named)
	if err != nil {
		return fmt.Errorf("%s: %v", where, err)
	}
	if u != named {
		return fmt.Errorf("%s: %s is drawn as %s, the unit to name", where, named, u)
	}
	return nil
}

// answers are a narrative's questions and answers as the site holds
// them, typeset, those in another tongue with them.
func (s *Site) answers(written []NarrativeAnswer) ([]NarrativeAnswer, error) {
	set := []NarrativeAnswer{}
	for i, qa := range written {
		where := fmt.Sprintf("question %d", i+1)
		var typed NarrativeAnswer
		var err error
		if typed.Question, err = s.text(qa.Question, where); err != nil {
			return nil, err
		}
		if typed.Answer, err = s.text(qa.Answer, where); err != nil {
			return nil, err
		}
		for _, tongue := range slices.Sorted(maps.Keys(narrativeTongues)) {
			said := qa.in(tongue)
			if (said == nil) != (written[0].in(tongue) == nil) {
				return nil, fmt.Errorf("%s: a narrative gives every question in %s or none, and this one differs from question 1", where, tongue)
			}
			if said == nil {
				continue
			}
			in := fmt.Sprintf("%s in %s", where, tongue)
			var again NarrativeSaid
			if again.Question, err = s.text(said.Question, in); err != nil {
				return nil, err
			}
			if again.Answer, err = s.text(said.Answer, in); err != nil {
				return nil, err
			}
			typed.Zh = &again
		}
		set = append(set, typed)
	}
	return set, nil
}

// set is a narrative as the site holds it, its formulas typeset, or the
// error Narrate refuses it with.
func (s *Site) set(id string, n *Narrative) (*Narrative, error) {
	w := n.Watershed
	if u, err := s.fold.resolve(id); err != nil {
		return nil, err
	} else if u != id {
		return nil, fmt.Errorf("%s is drawn as %s: a narrative is the unit's", id, u)
	}
	if w.Nodes[w.Root] != id {
		return nil, fmt.Errorf("the watershed's root %q is %q, not %s", w.Root, w.Nodes[w.Root], id)
	}
	for _, key := range slices.Sorted(maps.Keys(w.Nodes)) {
		if err := s.unit(w.Nodes[key], fmt.Sprintf("node %q", key)); err != nil {
			return nil, err
		}
	}
	told := &Narrative{Watershed: NarrativeWatershed{Root: w.Root, Direction: w.Direction, Nodes: w.Nodes}}
	// What a member stands on: every member the corpus reaches from it
	// along its citations, read once for each member an edge runs to.
	under := map[string]map[string]bool{}
	standsOn := func(user, premise string) bool {
		reached, read := under[user]
		if !read {
			reached = map[string]bool{}
			for todo := []string{user}; len(todo) > 0; {
				m, held := s.corpus.Resolve(todo[len(todo)-1])
				if !held {
					panic(fmt.Sprintf("visualize: the corpus cites %s and holds no such member", todo[len(todo)-1]))
				}
				todo = todo[:len(todo)-1]
				for _, dep := range m.Deps {
					if !reached[dep] {
						reached[dep] = true
						todo = append(todo, dep)
					}
				}
			}
			under[user] = reached
		}
		return reached[premise]
	}
	var err error
	if told.Watershed.Title, err = s.text(w.Title, "the watershed's title"); err != nil {
		return nil, err
	}
	for i, stream := range w.Streams {
		where := fmt.Sprintf("stream %d, %q", i, stream.Title)
		for _, edge := range stream.Edges {
			for _, end := range edge {
				if _, node := w.Nodes[end]; !node {
					return nil, fmt.Errorf("%s: the edge %s → %s ends at %q, no node", where, edge[0], edge[1], end)
				}
			}
			if !standsOn(w.Nodes[edge[1]], w.Nodes[edge[0]]) {
				return nil, fmt.Errorf("%s: the edge %s → %s is no longer the corpus's: the proof of %s does not stand on %s", where, edge[0], edge[1], w.Nodes[edge[1]], w.Nodes[edge[0]])
			}
		}
		typed := NarrativeStream{Edges: stream.Edges}
		if typed.Title, err = s.text(stream.Title, where); err != nil {
			return nil, err
		}
		if typed.Description, err = s.text(stream.Description, where); err != nil {
			return nil, err
		}
		told.Watershed.Streams = append(told.Watershed.Streams, typed)
	}
	if told.QA, err = s.answers(n.QA); err != nil {
		return nil, err
	}
	return told, nil
}

// owned are the ids of the units the site gives a page of their own, in
// order: those it is told to (Own) and those with a narrative
// (Narrate).
func (s *Site) owned() []string {
	ids := map[string]bool{}
	for id := range s.own {
		ids[id] = true
	}
	for id := range s.told {
		ids[id] = true
	}
	return slices.Sorted(maps.Keys(ids))
}

// Told is the narratives the site holds, by the id of the unit each is
// of, as their pages show them: their formulas typeset.
func (s *Site) Told() map[string]Narrative {
	told := make(map[string]Narrative, len(s.told))
	for id, held := range s.told {
		told[id] = *held.narrative
	}
	return told
}

// hasOwn says whether the site gives a unit a page of its own (owned).
func (s *Site) hasOwn(id string) bool {
	_, own := s.own[id]
	return own || s.told[id] != nil
}

// narrativeFileOf is the file of the site at a narrative's path, or at
// that of its proof's data, computed from the corpus (proofdata.Of).
func (s *Site) narrativeFileOf(path string) ([]byte, error) {
	id, part, ok := narrativeAt(path)
	if !ok || s.told[id] == nil {
		return nil, fmt.Errorf("%w: %s", ErrNoPage, path)
	}
	told := s.told[id]
	switch part {
	case "":
		return encode(told.narrative), nil
	case narrativeDataPart:
	default:
		return nil, fmt.Errorf("%w: %s", ErrNoPage, path)
	}
	told.computed.Do(func() {
		computed, err := proofdata.Of(s.corpus, id, proofDataPreviews)
		if err != nil {
			told.dataErr = err
			return
		}
		told.data = encode(computed)
	})
	return told.data, told.dataErr
}
