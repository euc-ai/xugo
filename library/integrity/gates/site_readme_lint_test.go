package gates

import (
	"fmt"
	"html"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/library/index"
	"github.com/euc-ai/xugo/library/landmarks"
	"github.com/euc-ai/xugo/library/visualize"
)

// The site's pages, written by hand, and the README every page quoting
// it must quote.
const (
	siteTree     = "site"
	siteReadme   = "README.md"
	quoteFrom    = "<!-- from "
	quoteEnd     = "<!-- end "
	quoteMarkEnd = " -->"
)

// THE SITE QUOTES THE README WORD FOR WORD. A page under site/ marks
// what it says in a root README's words, between `<!-- from <file> -->`
// and `<!-- end <file> -->`: the front page quotes README.md's opening
// and its folded questions, and a page under site/zh/ quotes
// README.zh-CN.md once it is translated. Read in order, a page's spans
// from one file say what that file says after its first paragraph, the
// line that links the website and the other language, and after its
// title, which the page heads in its own markup. So nothing but
// this test keeps the README and the site one text, and it compares what
// a reader reads: the words, not the markup. Markdown's emphasis, inline
// code, list and quote markers, the arrows of a sequence and a link's
// address are not words, nor are the page's tags; a link's text is.
// The first word where the two part fails the test, with the words
// around it on each side; either text may be the one to change.
//
// The population is every .html file under site/, found by walking, and
// README.md must be quoted by one of them: the front page is its copy.
func TestLintSiteQuotesReadme(t *testing.T) {
	wholeCorpusGate(t)
	root := filepath.Join(moduleRoot, siteTree)
	quoted := map[string]bool{}
	err := filepath.WalkDir(root, func(file string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() || filepath.Ext(file) != ".html" {
			return err
		}
		src, err := os.ReadFile(file)
		if err != nil {
			return err
		}
		page, _ := filepath.Rel(moduleRoot, file)
		spans, err := siteQuotes(string(src))
		if err != nil {
			t.Errorf("%s: %v", page, err)
			return nil
		}
		for _, readme := range slices.Sorted(maps.Keys(spans)) {
			quoted[readme] = true
			text, err := os.ReadFile(filepath.Join(moduleRoot, readme))
			if err != nil {
				t.Errorf("%s quotes %s, which the tree does not hold: %v", page, readme, err)
				continue
			}
			want := markdownWords(readmeBody(string(text)))
			got := htmlWords(strings.Join(spans[readme], " "))
			if at, ok := firstDifference(want, got); !ok {
				t.Errorf("%s and %s part at word %d:\n    %s reads  %s\n    the page reads %s\n"+
					"    The page's spans marked `%s%s%s` say what %s says after its first paragraph and its title; "+
					"change the one that is behind.",
					page, readme, at+1, readme, around(want, at), around(got, at),
					quoteFrom, readme, quoteMarkEnd, readme)
			}
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if !quoted[siteReadme] {
		t.Errorf("no page under %s/ quotes %s: the front page marks its opening and its questions "+
			"between `%s%s%s` and `%s%s%s`", siteTree, siteReadme,
			quoteFrom, siteReadme, quoteMarkEnd, quoteEnd, siteReadme, quoteMarkEnd)
	}
}

// THE LANDMARKS PAGES HOLD THE LIST AS WRITTEN. The list of landmarks is
// one file, site/landmarks.json; package landmarks writes it into
// landmarks.html and zh/landmarks.html between the marks of their table
// of contents and their topic sections, and each page keeps its own
// opening and navigation outside them. This test writes the list into
// each page in memory and fails on a page that would change: one whose
// list was edited by hand, or a list edited and not written. The list
// itself is read strictly (an unknown field, an empty one, an anchor used
// twice fail), and so are the marks (each pair once per page).
func TestLintSiteLandmarksCurrent(t *testing.T) {
	wholeCorpusGate(t)
	site := filepath.Join(moduleRoot, siteTree)
	stale, err := landmarks.Stale(site)
	if err != nil {
		t.Fatal(err)
	}
	for _, page := range stale {
		t.Errorf("stale %s/%s: its list is not %s/%s as written — edit the list there, never between the "+
			"page's marks, and run `go generate ./library/landmarks`", siteTree, page, siteTree, landmarks.ListFile)
	}
}

// EVERY LANDMARK IS A MEMBER WITH A PAGE OF ITS OWN. A row links its
// member's own page in the corpus browser, which the published site holds
// because `xugo browse --write --landmarks site` gives each row's member
// one (visualize.Site.Own); a member that is no unit of the corpus — a
// name mistyped, a member renamed or retired since the row was written —
// or a part of a door call, whose page is the call's, has none, and the
// publish refuses the list. This test holds each row to the same rule
// against the corpus as it stands.
func TestLintSiteLandmarksNameMembers(t *testing.T) {
	wholeCorpusGate(t)
	list, err := landmarks.Load(filepath.Join(moduleRoot, siteTree))
	if err != nil {
		t.Fatal(err)
	}
	c, err := index.Load(corpusRoot)
	if err != nil {
		t.Fatal(err)
	}
	site := visualize.NewSite(c, "lint")
	rows := 0
	for _, s := range list.Subjects {
		for _, r := range s.Rows {
			rows++
			if err := site.Own(map[string]string{r.Member: r.What}); err != nil {
				t.Errorf("%s/%s, subject %q: %s has no page of its own: %v", siteTree, landmarks.ListFile, s.ID, r.Member, err)
			}
		}
	}
	if rows == 0 {
		t.Fatalf("%s/%s lists no landmark", siteTree, landmarks.ListFile)
	}
}

// EVERY NARRATIVE STANDS ON THE CORPUS AS IT IS. A file under
// site/narrative/ tells the proof of one unit: the members its watershed
// names, the citations its streams draw, the members its prose links and
// the formulas it writes. A member moved, renamed or retired since, or a
// proof that no longer stands on a premise an edge draws, leaves it naming
// what the corpus does not hold, and the site refuses it
// (visualize.Site.Narratives), in `xugo browse` and in the published
// site's build. This test reads the directory by that rule against the
// corpus as it stands, and holds the narratives to what their pages need
// beside it: there is one at least, every question and answer is given in
// Chinese as well, and once the formulas are typeset no `$` is left
// outside a code span of an answer.
func TestLintSiteNarratives(t *testing.T) {
	wholeCorpusGate(t)
	c, err := index.Load(corpusRoot)
	if err != nil {
		t.Fatal(err)
	}
	site := visualize.NewSite(c, "lint")
	if err := site.Narratives(filepath.Join(moduleRoot, siteTree, visualize.NarrativeDir)); err != nil {
		t.Fatalf("%v — a narrative names what the corpus no longer holds: point it at the member's id as the corpus has it, or redraw its outline", err)
	}
	told := site.Told()
	if len(told) == 0 {
		t.Fatalf("%s/%s holds no narrative", siteTree, visualize.NarrativeDir)
	}
	for _, id := range slices.Sorted(maps.Keys(told)) {
		n := told[id]
		inZh := 0
		for _, qa := range n.QA {
			if qa.Zh != nil {
				inZh++
			}
		}
		t.Logf("%s: %d members in %d streams, %d questions, %d of them in Chinese", id, len(n.Watershed.Nodes), len(n.Watershed.Streams), len(n.QA), inZh)
		for _, stream := range n.Watershed.Streams {
			if strings.Contains(stream.Title+stream.Description, "$") {
				t.Errorf("%s: the stream %q holds a `$` that opens no formula", id, stream.Title)
			}
		}
		for i, qa := range n.QA {
			if strings.Contains(narrativeCodeSpan.ReplaceAllString(qa.Question+qa.Answer, ""), "$") {
				t.Errorf("%s: question %d holds a `$` that opens no formula", id, i+1)
			}
			if qa.Zh == nil || strings.TrimSpace(qa.Zh.Question) == "" || strings.TrimSpace(qa.Zh.Answer) == "" {
				t.Errorf("%s: question %d is not given in Chinese", id, i+1)
			}
		}
	}
}

// narrativeCodeSpan is a code span of a narrative's prose: the typesetter
// sets no formula inside one, so a `$` there is the code's.
var narrativeCodeSpan = regexp.MustCompile("`[^`]*`")

// siteQuotes are a page's spans by the file each quotes, in the page's
// order. A span opened and not closed, or closed by another file's
// mark, is a defect of the page.
func siteQuotes(page string) (map[string][]string, error) {
	spans := map[string][]string{}
	for rest := page; ; {
		open := strings.Index(rest, quoteFrom)
		if open < 0 {
			return spans, nil
		}
		rest = rest[open+len(quoteFrom):]
		name, after, ok := strings.Cut(rest, quoteMarkEnd)
		if !ok || strings.ContainsAny(name, " \n<>") {
			return nil, fmt.Errorf("a `%s` mark names no file", quoteFrom)
		}
		closing := quoteEnd + name + quoteMarkEnd
		body, tail, ok := strings.Cut(after, closing)
		if !ok {
			return nil, fmt.Errorf("the span quoting %s is not closed by `%s`", name, closing)
		}
		if strings.Contains(body, quoteFrom) {
			return nil, fmt.Errorf("the span quoting %s holds another span", name)
		}
		spans[name] = append(spans[name], body)
		rest = tail
	}
}

// readmeBody is a README after its first paragraph and its title: a
// heading line that opens what follows the paragraph is the page's own
// heading, not a quotation.
func readmeBody(text string) string {
	_, body, _ := strings.Cut(strings.TrimLeft(text, "\n"), "\n\n")
	if strings.HasPrefix(body, "# ") {
		_, body, _ = strings.Cut(body, "\n")
	}
	return body
}

var (
	mdFence    = regexp.MustCompile("^\\s*```")
	mdMarker   = regexp.MustCompile(`^\s*(?:[-*]|\d+\.|>|→)\s+`)
	mdLink     = regexp.MustCompile(`\[([^\]]+)\]\([^)\s]+\)`)
	mdAutolink = regexp.MustCompile(`<(https?://[^>\s]+)>`)
	mdTag      = regexp.MustCompile(`</?(details|summary|code)>`)
	mdItalic   = regexp.MustCompile(`(^|[^\w*])\*([^*\s][^*]*?)\*`)
	htmlTag    = regexp.MustCompile(`<!--.*?-->|<(/?)([a-zA-Z][a-zA-Z0-9]*)[^>]*>`)
)

// markdownWords are the words a reader of Markdown reads: a fenced block
// as it stands, inline code as it stands, and elsewhere a link's text, a
// bare address, the text inside emphasis, without the markers that open
// a list item, a quotation or a step of an arrowed sequence, and without
// the tags of a details block or of code written as HTML, where GitHub
// reads no Markdown (a summary line is one).
func markdownWords(text string) []string {
	var out strings.Builder
	fenced := false
	for _, line := range strings.Split(text, "\n") {
		if mdFence.MatchString(line) {
			fenced = !fenced
			out.WriteString(" ")
			continue
		}
		if fenced {
			out.WriteString(line + "\n")
			continue
		}
		line = mdMarker.ReplaceAllString(line, "")
		for i, part := range strings.Split(line, "`") {
			if i%2 == 1 {
				out.WriteString(part)
				continue
			}
			part = mdLink.ReplaceAllString(part, "$1")
			part = mdAutolink.ReplaceAllString(part, "$1")
			part = mdTag.ReplaceAllStringFunc(part, func(tag string) string {
				if htmlBlocks[mdTag.FindStringSubmatch(tag)[1]] {
					return " "
				}
				return ""
			})
			part = strings.ReplaceAll(part, "**", "")
			part = mdItalic.ReplaceAllString(part, "$1$2")
			out.WriteString(part)
		}
		out.WriteString("\n")
	}
	return strings.Fields(out.String())
}

// htmlBlocks are the tags that stand between words; any other tag is
// inside a run of text and parts no word.
var htmlBlocks = map[string]bool{
	"p": true, "div": true, "ul": true, "ol": true, "li": true, "details": true, "summary": true,
	"h1": true, "h2": true, "h3": true, "h4": true, "h5": true, "h6": true, "pre": true,
	"blockquote": true, "br": true, "table": true, "tr": true, "td": true, "th": true, "section": true,
}

// htmlWords are the words a reader of a page reads: its text, its
// entities read, without its tags and comments.
func htmlWords(text string) []string {
	text = htmlTag.ReplaceAllStringFunc(text, func(tag string) string {
		m := htmlTag.FindStringSubmatch(tag)
		if m[2] != "" && htmlBlocks[strings.ToLower(m[2])] {
			return " "
		}
		return ""
	})
	return strings.Fields(html.UnescapeString(text))
}

// firstDifference is the first index at which two word sequences differ,
// and false; or true where they are one sequence.
func firstDifference(a, b []string) (int, bool) {
	for i := range min(len(a), len(b)) {
		if a[i] != b[i] {
			return i, false
		}
	}
	if len(a) != len(b) {
		return min(len(a), len(b)), false
	}
	return 0, true
}

// around is the words before and after an index, the word at it marked.
func around(words []string, at int) string {
	const span = 8
	from, to := max(0, at-span), min(len(words), at+span)
	var b strings.Builder
	b.WriteString("…")
	for i := from; i < to; i++ {
		if i == at {
			b.WriteString(" ⟦" + words[i] + "⟧")
		} else {
			b.WriteString(" " + words[i])
		}
	}
	if at >= len(words) {
		b.WriteString(" ⟦end⟧")
	}
	return b.String() + " …"
}
