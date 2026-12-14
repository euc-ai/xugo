package gates

import (
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/library/visualize"
)

// A README FORMULA IN LATEX IS ONE GITHUB AND THE CORPUS BROWSER
// TYPESET. A chapter README writes in LaTeX the formulas Unicode cannot
// set plainly (library/chapter_constitution.md, the paragraph on
// formulas in a README): inline as `$…$` on one line, a
// display as a `$$` line, the formula, and a closing `$$` line. GitHub
// reads the math out of the markdown, but it still applies markdown's
// backslash escapes inside it and still reads a table row's pipes, so a
// formula can render as something else with no error anywhere:
//
//   - a backslash before ASCII punctuation is markdown's escape, and
//     the backslash is gone before the math is typeset: `\,` reaches
//     the renderer as `,`, `\{` as `{`, `\|` as `|`;
//   - a `*` in inline math pairs with another as emphasis, and the
//     span is no longer math (`p^*` is `p^\ast`);
//   - a `|` in inline math ends a table cell, and is a hazard in prose
//     beside one (`\lvert x \rvert`, `\lVert u \rVert`);
//   - a `$` with no partner on its line, or a span opening or closing
//     on a space, is not math at all.
//
// The corpus browser (`xugo browse`) sets the formulas of a README's
// title line, its introduction and its member rows itself, as MathML,
// with a reader that knows the LaTeX library/visualize/tex.go lists and
// no more, and a page holding a formula it cannot read fails. A formula
// clear of the traps above is read by that reader
// (visualize.CheckFormula), wherever in the README it stands: a formula
// no page sets is one an edit moves onto a page, a row whose member
// loses its doc comment or a paragraph moved into the introduction.
// TestLintPageFormulas reads the words the pages set the way they read
// them.
//
// A code span is the corpus's spelling or a quotation and is not read.
func TestLintReadmeMath(t *testing.T) {
	proofs := filepath.Join(moduleRoot, "library", "proofs")
	readmes := 0
	err := filepath.WalkDir(proofs, func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() || d.Name() != "README.md" || lintWalkSkips(t, path, false) {
			return err
		}
		readmes++
		src, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(moduleRoot, path)
		for _, p := range readmeProblems(string(src)) {
			t.Errorf("%s:%d: %s", rel, p.line, p.text)
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if wholeCorpus(t) && readmes == 0 {
		t.Fatalf("found no README.md under %q", proofs)
	}
}

type readmeProblem struct {
	line int
	text string
}

var (
	readmeCodeSpan    = regexp.MustCompile("`[^`]*`")
	readmeInlineMath  = regexp.MustCompile(`\$([^$]*)\$`)
	readmeEscapedMark = regexp.MustCompile(`\\[!-/:-@\[-` + "`" + `{-~]`)
)

// readmeProblems lists what GitHub or the corpus browser would not
// typeset as written: the formulas of a README's $$ blocks and its
// inline $…$ spans, fenced code and code spans passed over. A formula
// GitHub would not read as written is not read again by the browser's
// reader.
func readmeProblems(text string) []readmeProblem {
	var out []readmeProblem
	add := func(line int, text string) {
		out = append(out, readmeProblem{line, text})
	}
	escapes := func(line int, tex string) bool {
		if m := readmeEscapedMark.FindString(tex); m != "" {
			add(line, "`"+m+"` in math is markdown's escape, and GitHub drops the backslash before typesetting. "+
				"Write the command another way (`\\lbrace`, `\\lVert`), or leave the spacing out.")
			return true
		}
		return false
	}
	browser := func(line int, tex string, display bool) {
		if err := visualize.CheckFormula(tex, display); err != nil {
			add(line, err.Error()+". The corpus browser's reader (library/visualize/tex.go) knows the LaTeX it lists "+
				"and no more, and a page holding a formula it cannot read fails: write the formula with commands it "+
				"knows (`\\to` for an arrow, words for its label), or teach it the command, with its case in tex_test.go.")
		}
	}
	fenced, display, opened := false, false, 0
	var formula []string
	escaped := false
	for k, raw := range strings.Split(text, "\n") {
		line := strings.TrimRight(raw, " \t\r")
		n := k + 1
		switch {
		case strings.HasPrefix(strings.TrimLeft(line, " \t"), "```"):
			fenced = !fenced
			continue
		case fenced:
			continue
		case line == "$$" && display:
			if !escaped {
				browser(opened, strings.Join(formula, " "), true)
			}
			display = false
			continue
		case line == "$$":
			display, opened, formula, escaped = true, n, nil, false
			continue
		case display:
			escaped = escapes(n, line) || escaped
			formula = append(formula, strings.TrimSpace(line))
			continue
		}
		bare := readmeCodeSpan.ReplaceAllString(line, "``")
		if strings.Contains(bare, "$$") {
			add(n, "a display formula is a `$$` line, the formula, and a `$$` line; `$$` inside a line is not one.")
			continue
		}
		if strings.Count(bare, "$")%2 != 0 {
			add(n, "a `$` with no partner on its line: an inline formula opens and closes on one line.")
			continue
		}
		for _, m := range readmeInlineMath.FindAllStringSubmatch(bare, -1) {
			tex := m[1]
			lost := true
			switch {
			case tex == "" || strings.TrimSpace(tex) != tex:
				add(n, "`$"+tex+"$` opens or closes on a space, and GitHub reads it as text: put the `$` against the formula.")
			case strings.Contains(tex, "*"):
				add(n, "`*` in `$"+tex+"$` pairs as markdown emphasis and the formula is lost: write `\\ast` (or `\\cdot` for a product).")
			case strings.Contains(tex, "|"):
				add(n, "`|` in `$"+tex+"$` ends a table cell: write `\\lvert … \\rvert` (`\\lVert … \\rVert` for a norm, `\\mid` for a divider).")
			default:
				lost = false
			}
			if !escapes(n, tex) && !lost {
				browser(n, tex, false)
			}
		}
	}
	if display {
		add(opened, "this `$$` opens a display formula that no `$$` line closes.")
	}
	return out
}

// readmeProblems passes code and the safe spellings, and names each
// trap once.
func TestReadmeMathProblems(t *testing.T) {
	for _, c := range []struct {
		text  string
		lines []int
	}{
		{"Plain `$x$` code, and $\\frac{1}{s-1}$ with $\\lvert x \\rvert$ and $p^\\ast$.", nil},
		{"$$\n\\sum_{n \\ge 1} n^{-s}\n$$", nil},
		{"```\n$ unpaired in a fence\n```", nil},
		{"a $ alone", []int{1}},
		{"$ x$ opens on a space", []int{1}},
		{"$p^*$ and $q^*$", []int{1, 1}},
		{"| `A` | $|x|$ |", []int{1}},
		{"thin $a\\,b$ and set $\\{x\\}$", []int{1, 1}},
		{"$$x$$ on one line", []int{1}},
		{"$$\n(s-1)\\,n\n$$", []int{2}},
		{"text\n$$\nnever closed", []int{2}},
		{"$0 \\to U \\xrightarrow{n} U$ and $\\frac{a}$", []int{1, 1}},
		{"$$\n\\sum_k\n\\nosuch\n$$", []int{1}},
	} {
		var lines []int
		for _, p := range readmeProblems(c.text) {
			lines = append(lines, p.line)
		}
		if !slices.Equal(lines, c.lines) {
			t.Errorf("readmeProblems(%q) on lines %v; want %v", c.text, lines, c.lines)
		}
	}
}
